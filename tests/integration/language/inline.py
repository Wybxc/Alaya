"""Local proofs with the same theorem elaborator as standalone modules."""
from pathlib import Path
import subprocess
import tempfile

from tests.support.replay import ROOT, require
from tests.support.staging import rust_env


def proofs(work):
    (work / "src").mkdir()
    (work / "Cargo.toml").write_text(f"""
[workspace]
[package]
name = "fresh-view"
version = "0.1.0"
edition = "2024"
[dependencies]
alaya = {{ path = "{ROOT}/crates/alaya" }}
[package.metadata.alaya.logic]
profile = "bi"
""")
    src = work / "src/lib.rs"
    original = """pub fn check(cell: &mut (u16, u16), n: i32) {
    alaya::proof! {
        let lower: proof!(n < n + 1) = auto();
        assert!(n + 1 <= n + 1, Int::next_le_of_lt(lower));
        assert!(cell.0 == cell.0, Eq::refl(cell.0));
        assert!(sep(own(cell.1),own(cell.0)), from((own(cell.0),own(cell.1)),
            |(a,b)| (b,a)));
    }
}"""
    for before, after, error in [
        ("", "", None),
        ("Eq::refl(cell.0)", "Eq::refl(7)", "target mismatch"),
        ("Int::next_le_of_lt(lower)", "{ let h = Int::le_refl(n); h }", "target mismatch"),
        ("(b,a)", "(b,b)", "selected twice"),
        ("(b,a)", "b", "exact mismatch"),
        ("(b,a)", "{ let h = lower; (b,a) }", "lower"),
        ("(own(cell.0),own(cell.1))", "(own(cell.1),own(cell.1))", "supplied"),
    ]:
        require(before in original, before)
        src.write_text(original.replace(before, after))
        result = subprocess.run(
            [ROOT / "target/debug/cargo-alaya", "check", "--lib", "--offline",
             "--no-search", "--deny-unverified"], text=True, cwd=work, capture_output=True,
            env=rust_env(), timeout=300)
        require("PANIC" not in result.stderr and "panicked" not in result.stderr and (
            result.returncode == 0 if error is None else
            result.returncode == 101 and error in result.stderr and "src/lib.rs:2:5:" in result.stderr), (after, result.stderr[-1400:]))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        proofs(Path(tmp))
    print("Checked scoped proofs and rejected incorrect evidence at a Rust program point.")
