"""Check both providers against one unchanged, compiled Lean client proof."""
import hashlib
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "../examples/borrowing/src"
LEAN = ROOT.parent / ".lake/build/lib/lean/Svr/Validation/Borrow"
FIXED = [SRC / "client.rs", ROOT.parent / "Svr/Validation/Borrow/Client.lean", ROOT.parent / "Svr/Validation/Borrow/Interface.lean",
         ROOT.parent / "Svr/Validation/Borrow/Link.lean", LEAN / "Client.olean", LEAN / "Link.olean",
         SRC / "scoped.rs", ROOT.parent / "Svr/Validation/Borrow/Blocks.lean", ROOT.parent / "Svr/Validation/Borrow/Bump.lean",
         ROOT.parent / "Svr/Validation/Borrow/BumpProof.lean", LEAN / "Blocks.olean", LEAN / "Bump.olean",
         LEAN / "BumpProof.olean", ROOT / "../examples/contracts/src/selectors.rs",
         ROOT / "../examples/contracts/tests/trait_client.rs", LEAN.parent / "Model/Contract.olean"]


def run(*args):
    subprocess.run(args, cwd=ROOT.parent, check=True, timeout=600)


def check(cond, what):
    if not cond:
        raise AssertionError(what)


def snapshot():
    return {str(p.relative_to(ROOT.parent)): (hashlib.sha256(p.read_bytes()).hexdigest(), p.stat().st_mtime_ns)
            for p in FIXED}


def compile_provider(raw):
    provider = "RawProvider" if raw else "SafeProvider"
    features = ["--features", "borrowing/raw"] if raw else []
    run("cargo", "test", "--locked", "-p", "borrowing", "-p", "contracts", *features)
    # Recheck only the provider translation and its instantiation of the existing theorem.
    run("lake", "env", "lean", ROOT / "proofs/borrowing" / f"{provider}.lean")


def main():
    run("lake", "build", "Svr.Validation.Borrow.Link", "Svr.Validation.Borrow.Traces", "Svr.Validation.Borrow.BumpProof",
        "BorrowControls", "Svr.Validation.Model.Contract")
    initial = snapshot()
    compile_provider(False)
    check(snapshot() == initial, "safe provider rebuilt or changed its client")
    compile_provider(True)
    check(snapshot() == initial, "raw provider rebuilt or changed its client")
    run("lake", "build", "BorrowExperiment")
    check(snapshot() == initial, "joint theorem rebuilt or changed the client")
    print("Both Rust provider tests shared the same client and compiled proof.")


if __name__ == "__main__":
    main()
