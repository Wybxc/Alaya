"""Link two current Cargo builds to one unchanged, compiled client proof."""
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "target/alaya"
CLIENTS = OUT / "clients/borrowing/lib.json"
PROOFS = CLIENTS.with_suffix(".proofs.json")
PROGRAM = OUT / "contracts/borrowing/lib.json"
FIXED = [
    CLIENTS,
    PROOFS,
    ROOT / ".lake/build/lib/lean/BorrowClients.olean",
    ROOT / "validation/proofs/borrowing/BorrowClients.lean",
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
    run("cargo", "test", "--locked", "-p", "validation-tests", "--test", "borrowing",
        "--test", "trait_client", *(["--features", "raw"] if raw else []))
    output = subprocess.check_output(
        ["cargo", "alaya", "build", "--locked", "-p", "borrowing", "--lib", "--deny-unverified",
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


def main():
    safe = build(False)
    run("lake", "build", "BorrowClients", "BorrowControls")
    initial = snapshot()
    run("lake", "build", "SafeProvider")
    check(snapshot() == initial, "safe provider rebuilt the client")
    raw = build(True)
    check(raw != safe, "both configurations resolved to the same rustc definition")
    check(snapshot() == initial, "raw provider changed the client interface or compiled proof")
    run("lake", "build", "RawProvider", "BorrowExperiment")
    check(snapshot() == initial, "joint proof rebuilt or changed the client")
    print("Both Cargo builds linked to the same compiled CFG proofs.")


if __name__ == "__main__":
    main()
