"""Link two builds of the Rust crate to one compiled client proof and compare the client MIR."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "out/m3"
SRC = ROOT / "crates/borrow/src"
LEAN = ROOT / ".lake/build/lib/lean/Svr/Borrow"
FIXED = [SRC / "client.rs", ROOT / "Svr/Borrow/Client.lean", ROOT / "Svr/Borrow/Interface.lean",
         ROOT / "Svr/Borrow/Link.lean", LEAN / "Client.olean", LEAN / "Link.olean",
         SRC / "scoped.rs", ROOT / "Svr/Borrow/Blocks.lean", ROOT / "Svr/Borrow/Bump.lean",
         ROOT / "Svr/Borrow/BumpProof.lean", LEAN / "Blocks.olean", LEAN / "Bump.olean",
         LEAN / "BumpProof.olean", ROOT / "crates/spec/src/selectors.rs",
         ROOT / "crates/spec/tests/trait_client.rs", LEAN.parent / "Model/Contract.olean"]


def run(*args):
    subprocess.run(args, cwd=ROOT, check=True, timeout=600)


def check(cond, what):
    if not cond:
        raise AssertionError(what)


def snapshot():
    return {str(p.relative_to(ROOT)): (hashlib.sha256(p.read_bytes()).hexdigest(), p.stat().st_mtime_ns)
            for p in FIXED}


def compile_provider(raw):
    provider = "RawProvider" if raw else "SafeProvider"
    features = ["--features", "svr-borrow/raw"] if raw else []
    cfg = ["--cfg", 'feature="raw"'] if raw else []
    run("cargo", "test", "--locked", "-p", "svr-borrow", "-p", "svr-spec", *features)
    mir = OUT / f"{provider}.mir"
    run("rustc", "--edition=2024", "--crate-name=svr_borrow", "--crate-type=lib",
        "--emit=mir", "-C", "overflow-checks=on", "-C", "debug-assertions=on",
        *cfg, SRC / "lib.rs", "-o", mir)
    # Recheck only the provider translation and its instantiation of the existing theorem.
    run("lake", "env", "lean", ROOT / f"{provider}.lean")
    text = mir.read_text()
    functions = {name: body for name, body in re.findall(
        r"^fn (\w+)\((.*?^\})", text, re.M | re.S)}
    callee = functions["larger_mut"]
    client = functions["increase_max"]
    check("larger_mut(" in client and "AddWithOverflow(" in client, "wrong call or integer semantics")
    scoped = functions["bump_twice"]
    check(scoped.count("larger_mut(") == 1 and scoped.count("AddWithOverflow(") == 2
          and scoped.count("Lt(") == 2 and scoped.count("switchInt(") == 2,
          "missing guarded updates")
    check(("&raw mut" in callee) == raw, "wrong provider")
    if raw:
        check(callee.count("&raw mut") == 2 and "&mut (*" in callee, "missing pointer operations")
    return functions


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    run("lake", "build", "Svr.Borrow.Link", "Svr.Borrow.Traces", "Svr.Borrow.BumpProof",
        "Svr.Borrow.ScopeTest", "Svr.Model.Contract")
    initial = snapshot()
    left = compile_provider(False)
    check(snapshot() == initial, "safe provider rebuilt or changed its client")
    right = compile_provider(True)
    check(snapshot() == initial, "raw provider rebuilt or changed its client")
    check(left["increase_max"] == right["increase_max"], "different client MIR")
    check(left["bump_twice"] == right["bump_twice"], "different scoped client MIR")
    check(left["larger_mut"] != right["larger_mut"], "same implementation")
    run("lake", "build", "BorrowExperiment")
    check(snapshot() == initial, "joint theorem rebuilt or changed the client")
    result = {"unchanged": {k: v[0] for k, v in initial.items()},
              "client_mir": hashlib.sha256(left["increase_max"].encode()).hexdigest(),
              "scoped_mir": hashlib.sha256(left["bump_twice"].encode()).hexdigest(),
              "provider_mir": [hashlib.sha256(d["larger_mut"].encode()).hexdigest()
                               for d in (left, right)]}
    (OUT / "comparison.json").write_text(json.dumps(result, indent=2) + "\n")
    print("Fresh provider checks shared the same client Rust, MIR, proof source and compiled theorems.")


if __name__ == "__main__":
    main()
