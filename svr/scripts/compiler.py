"""Exercise compiler boundaries using type-correct changes in a disposable workspace."""
from contextlib import contextmanager
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from staging import WORKSPACE, rust_env, stage

OUT = WORKSPACE / "target" / "compiler-controls"
CARGO_ALAYA = WORKSPACE / "target/debug/cargo-alaya"


@contextmanager
def change(file, *edits):
    original = file.read_text()
    updated = original
    for before, after in edits:
        if updated.count(before) != 1:
            raise ValueError(f"expected one mutation site for {before} in {file}")
        updated = updated.replace(before, after)
    file.write_text(updated)
    try:
        yield
    finally:
        file.write_text(original)


def downstream(root, env):
    """An independent crate may share an example's name and use only alaya."""
    src = root / "src"
    src.mkdir(parents=True)
    manifest = root / "Cargo.toml"
    manifest.write_text(f"""[workspace]
[package]
name = "contracts"
edition = "2024"
version = "0.0.0"
[features]
alternate = []
[dependencies]
alaya = {{ path = {json.dumps(str(WORKSPACE / "crates/alaya"))} }}
""")
    (src / "lib.rs").write_text("""
use alaya::spec::{Model, Shape, math::Sort, model};
#[alaya::logic(id = "demo.same")]
pub fn same(a: Int, b: Int) -> Prop { a == b }
#[alaya::goal(definitions(same))]
pub fn reflexive(n: Int) -> Prop { same(n, n) }
pub enum Sample { At(i32) }
pub enum Point {}
impl Sort for Point {
    fn shape() -> Shape { Shape::Named("point") }
}
impl Model for Sample {
    type Value = Point;
    #[model]
    fn model(self) -> Self::Value {
        match self { Self::At(x) => Self::Value::At(x.model()) }
    }
}
#[cfg(not(feature = "alternate"))]
use crate::same as local;
#[cfg(not(feature = "alternate"))]
#[alaya::module(definitions(self::local))]
pub mod first { pub fn keep(n: Int) -> proof!(same(n, n)) { unfold(same, Eq::refl(n)) } }
#[cfg(feature = "alternate")]
#[alaya::module]
pub mod second { pub fn pass(p: Prop, h: proof!(p)) -> proof!(p) { h } }
""")
    # Keep dependency resolution identical to the workspace even with a
    # populated registry and no network access.
    shutil.copyfile(WORKSPACE / "Cargo.lock", root / "Cargo.lock")
    shutil.copyfile(WORKSPACE / "rust-toolchain.toml", root / "rust-toolchain.toml")
    subprocess.check_call(["cargo", "metadata", "--offline", "--format-version=1"],
                          cwd=root, env=env, stdout=subprocess.DEVNULL)
    for name, flags in [("first", []), ("second", ["--features", "alternate"])]:
        report = json.loads(subprocess.check_output(
            [CARGO_ALAYA, "inspect", "--lib", "--offline", *flags], cwd=root, env=env))
        [module] = report["books"]
        [view] = report["declarations"]
        math = {(d["kind"], d["id"]) for d in report["math"]}
        if math != {("definition", "demo.same"), ("goal", "reflexive")}:
            raise AssertionError(report)
        if (module["item"] != f"contracts::{name}::BOOK" or "bindings" in report
                or module["definitions"] != (["contracts::same"] if name == "first" else [])
                or view["kind"] != "model" or view["value"] != "Point"):
            raise AssertionError(report)
    print("Checked independent model resolution and cfg selection", flush=True)


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    env = rust_env(CARGO_TARGET_DIR=str(OUT / "build"))
    with tempfile.TemporaryDirectory(dir=OUT) as tmp:
        downstream(Path(tmp) / "downstream", env)
        repo = stage(Path(tmp))
        fixtures = repo / "fixtures"
        fixtures.mkdir()
        for key in ("models", "selectors", "dispatch", "runtime/owned", "transform/substitution"):
            dest = fixtures / f"{key}.json"
            dest.parent.mkdir(exist_ok=True)
            shutil.copyfile(WORKSPACE / "svr/fixtures" / f"{key}.json", dest)
        spec = repo / "../examples/contracts/src"
        library = spec / "lib.rs"
        selectors = spec / "selectors.rs"

        def unchanged(key):
            output = subprocess.check_output(["cargo", "run", "-q", "--offline", "--locked",
                                              "-p", "contracts", "--", key], cwd=repo, env=env)
            if json.loads(output) != json.loads((fixtures / f"{key}.json").read_text()):
                raise AssertionError(f"mutation changed the erased {key} descriptor")

        def reject(package, reason, *options):
            result = subprocess.run([CARGO_ALAYA, "check", "--offline", "-p", package, "--lib", *options],
                                    cwd=repo, env=env, capture_output=True, text=True, timeout=240)
            if result.returncode != 1 or reason not in result.stderr:
                raise AssertionError((reason, result.returncode, result.stderr[-1200:]))
            print("Rejected", reason, flush=True)

        # Two active modules share a short name only with the comparison
        # feature. Neither an ambiguous nor an inactive selection may pass.
        reject("laws", "ambiguous proof module lambda", "--features", "comparison", "--module", "lambda")
        reject("laws", "no active proof module casts::lambda", "--module", "casts::lambda")

        with change(library, ("integer: Declaration<i64>", "integer: Declaration<i32>"),
                    ("word: Declaration<i32>", "word: Declaration<i64>")):
            unchanged("models")
            reject("contracts", "Rust model mismatch for integer")
        with change(selectors, ("larger_mut as select_larger", "first as select_larger")):
            unchanged("selectors")
            reject("contracts", "dispatch.json differs")
        with change(selectors, ("input <= chosen", "chosen <= input")):
            reject("contracts", "selectors.json differs")
        with change(selectors, ("maximum(a, b)", "maximum(b, a)")):
            reject("contracts", "changed argument or order")
        with change(selectors, ("maximum(a, b)", "{ let _ = maximum(a, b); a }")):
            reject("contracts", "expected to return the direct call result")
        with change(repo / "../examples/expressions/src/simplifier.rs", ("Const(0) => x", "Const(0) => Const(0)")):
            reject("expressions", "owned.json differs")
        with change(repo / "../examples/substitution/src/lib.rs", ("i == slot", "i != slot")):
            reject("substitution", "substitution.json differs")


if __name__ == "__main__":
    main()
