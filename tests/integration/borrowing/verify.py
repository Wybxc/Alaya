"""Link two current Cargo builds to one unchanged, compiled client proof."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
OUT = ROOT / "examples/target/alaya"
CLIENTS = OUT / "clients/borrowing/lib.json"
PROOFS = CLIENTS.with_suffix(".proofs.json")
PROGRAM = OUT / "contracts/borrowing/lib.json"
FIXED = [
    CLIENTS,
    PROOFS,
    ROOT / "tests/.lake/build/lib/lean/BorrowClients.olean",
    ROOT / "tests/integration/borrowing/proofs/BorrowClients.lean",
    ROOT / "examples/borrowing/src/client.rs",
    ROOT / "examples/borrowing/src/scoped.rs",
]


def run(*args):
    subprocess.run(args, cwd=ROOT, check=True, timeout=600)


def check(cond, what):
    if not cond:
        raise AssertionError(what)


def snapshot():
    return {str(p.relative_to(ROOT)): (hashlib.sha256(p.read_bytes()).hexdigest(), p.stat().st_mtime_ns)
            for p in FIXED}


def build(raw):
    features = ["--features", "borrowing/raw"] if raw else []
    run("cargo", "test", "--locked", "--manifest-path", "tests/Cargo.toml", "-p", "integration-tests", "--test", "borrowing",
        "--test", "trait_client", *(["--features", "raw"] if raw else []))
    output = subprocess.check_output(
        ["cargo", "alaya", "build", "--manifest-path", "examples/Cargo.toml", "--locked", "-p", "borrowing", "--lib", "--deny-unverified",
         "--message-format=json", *features], cwd=ROOT, timeout=600, text=True)
    events = [json.loads(line) for line in output.splitlines()]
    mode = "raw" if raw else "safe"
    saved = OUT / f"borrowing/{mode}.json"
    saved.parent.mkdir(exist_ok=True)
    saved.write_bytes(PROGRAM.read_bytes())
    data = json.loads(saved.read_bytes())
    bodies = {f["name"]: f for f in data["functions"]}
    provider = bodies[f"borrowing::{mode}::larger_mut"]
    clients = json.loads(CLIENTS.read_bytes())["clients"]
    expected = {"borrowing::client::increase_max", "borrowing::scoped::bump_twice"}
    check({c["name"] for c in clients} == expected, "missing client")
    check(set(json.loads(PROOFS.read_bytes())) == expected, "missing client proof")
    if raw:
        check({e["name"] for e in events if e["reason"] == "svr-client-replay"} == expected,
              "cargo alaya did not recheck both client proofs")
    for c in clients:
        item = bodies[c["name"]]
        check(item["imports"] == [provider["identity"]] == item["evidence"]["imports"],
              "incorrect rustc binding")
        check(c["slots"] == [provider["evidence"]["public"]], "different public specification")
        check(not ({"identity", "imports", "evidence"} & c.keys()), "implementation in client")
    return provider["identity"]


def check_mutations():
    """Remove receipts so each malformed body faces the rules themselves."""
    data = json.loads((OUT / "borrowing/raw.json").read_bytes())
    bodies = {f["name"]: f for f in data["functions"]}
    provider = bodies["borrowing::raw::larger_mut"]
    caller = bodies["borrowing::client::increase_max"]

    def reject(reason, *items):
        with tempfile.TemporaryDirectory() as temp:
            file = Path(temp) / "invalid.json"
            file.write_text(json.dumps({**data, "functions": [
                {**f, "evidence": None} for f in items]}))
            result = subprocess.run(["lake", "env", ".lake/build/bin/alaya-proof",
                                     "check-program", file, "--client-proofs", PROOFS],
                                    cwd=ROOT, text=True, capture_output=True, timeout=120)
            msg = result.stdout + result.stderr
            check(result.returncode == 1 and reason in msg and "PANIC" not in msg,
                  (reason, msg[-1000:]))
            print("Rejected", reason, flush=True)

    def statements(item, op):
        return next((b["statements"], i) for b in item["body"]["blocks"]
                    for i, s in enumerate(b["statements"]) if s[0] == op)

    duplicate = deepcopy(provider)
    block, i = statements(duplicate, "recover")
    # Keep the register allocation and all original MIR indices meaningful.
    bb = next(j for j, b in enumerate(duplicate["body"]["blocks"]) if b["statements"] is block)
    block.insert(i + 1, deepcopy(block[i]))
    for loan in duplicate["loans"]:
        for point in [loan["issued"], loan["activation"], *loan["ends"]]:
            if point and point[0] == bb and point[1] > i:
                point[1] += 1
    for _, point, *_ in duplicate["proofs"]:
        if point[0] == bb and point[1] > i:
            point[1] += 1
    reject("no live loan", duplicate)
    beyond = deepcopy(provider)
    block, i = statements(beyond, "raw")
    block[i][2]["projection"][-1]["field"] = 2
    reject("invalid field projection", beyond)
    wrong = deepcopy(provider)
    block, i = statements(wrong, "raw")
    projection = block[i][2]["projection"][-1]
    projection["field"] = 1 - projection["field"]
    reject("contract verification failed for " + provider["name"], wrong)
    lost = deepcopy(caller)
    [writes] = [(b["statements"], i) for b in lost["body"]["blocks"]
                for i, s in enumerate(b["statements"]) if s[0] == "assign" and "deref" in s[1]["projection"]]
    block, i = writes
    block[i] = ["nop"]
    reject("contract verification failed for " + caller["name"], provider, lost)
    missing = deepcopy(caller)
    missing["imports"] = ["0" * 32]
    reject("unknown, recursive or forward call", provider, missing)


def main():
    safe = build(False)
    run("lake", "-d", "tests", "build", "BorrowClients")
    initial = snapshot()
    run("lake", "-d", "tests", "build", "SafeProvider")
    check(snapshot() == initial, "safe provider rebuilt the client")
    raw = build(True)
    check(raw != safe, "both configurations resolved to the same rustc definition")
    check(snapshot() == initial, "raw provider changed the client interface or compiled proof")
    run("lake", "-d", "tests", "build", "RawProvider", "BorrowExperiment", "BorrowControls")
    check(snapshot() == initial, "joint proof rebuilt or changed the client")
    check_mutations()
    print("Both Cargo builds linked to the same compiled CFG proofs.")


if __name__ == "__main__":
    main()
