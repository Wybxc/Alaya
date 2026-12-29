"""Exercise compiler boundaries using type-correct changes in a disposable workspace."""
from contextlib import contextmanager
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from tests.support.staging import WORKSPACE, rust_env, stage

OUT = WORKSPACE / "target" / "compiler-controls"
PROBE = WORKSPACE / "tests/target/debug/compiler-probe"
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
members = ["reader"]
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
    const SHAPE: Shape = Shape::Named("point");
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
#[cfg(test)]
#[alaya::module]
mod harness { pub fn keep(p: Prop, h: proof!(p)) -> proof!(p) { h } }
""")
    # Same crate name as the library, different target. Its ordinary library
    # dependency must not turn into another selected verification target.
    (src / "main.rs").write_text("""
#[alaya::module]
mod cli { pub fn keep(p: Prop, h: proof!(p)) -> proof!(p) { h } }
fn main() {}
""")
    reader = root / "reader"
    (reader / "src").mkdir(parents=True)
    (reader / "Cargo.toml").write_text("""[package]
name = "reader"
version = "0.0.0"
edition = "2024"
[dependencies]
contracts = { path = ".." }
""")
    (reader / "src/lib.rs").write_text("pub use contracts::Sample;\n")
    # Keep dependency resolution identical to the workspace even with a
    # populated registry and no network access.
    shutil.copyfile(WORKSPACE / "Cargo.lock", root / "Cargo.lock")
    shutil.copyfile(WORKSPACE / "rust-toolchain.toml", root / "rust-toolchain.toml")
    subprocess.check_call(["cargo", "metadata", "--offline", "--format-version=1"],
                          cwd=root, env=env, stdout=subprocess.DEVNULL)
    def inspect(*flags):
        result = subprocess.check_output(
            [CARGO_ALAYA, "inspect", "--frozen", "-q", *flags], cwd=root, env=env)
        return json.loads(result)["targets"]

    for name, flags in [("first", []), ("second", ["--features", "alternate"])]:
        [report] = inspect("--lib", *flags)
        [module] = report["books"]
        [view] = report["declarations"]
        math = {(d["kind"], d["id"]) for d in report["math"]}
        if math != {("definition", "demo.same"), ("goal", "reflexive")}:
            raise AssertionError(report)
        if (module["item"] != f"contracts::{name}::BOOK" or "bindings" in report
                or module["definitions"] != (["contracts::same"] if name == "first" else [])
                or view["kind"] != "model" or view["value"] != "Point"):
            raise AssertionError(report)
    # A successfully compiled proof cannot hide an uninterpreted model.
    strict = subprocess.run([CARGO_ALAYA, "check", "--lib", "--deny-unverified", "--frozen"],
                            capture_output=True, text=True, env=env, cwd=root)
    if strict.returncode != 101 or "separate Lean interpretation" not in strict.stderr:
        raise AssertionError(("expected unverified declarations", strict.stderr[-700:]))

    def selected(*flags):
        return sorted((t["target"]["kind"][0], t["crate"], t["test"],
                       sorted(b["module"] for b in t["books"])) for t in inspect(*flags))

    lib = ("lib", "contracts", False, ["first"])
    binary = ("bin", "contracts", False, ["cli"])
    dependency = ("lib", "reader", False, [])
    if selected() != [binary, lib] or selected("--bin", "contracts") != [binary]:
        raise AssertionError("default members or same-name binary selection changed")
    # Interleave a normal Cargo check, a warm run and a change of root set.
    subprocess.check_call(["cargo", "check", "-q", "--frozen", "--workspace"], cwd=root, env=env)
    if selected("--workspace", "--exclude", "contracts") != [dependency]:
        raise AssertionError("an excluded dependency was verified as a root")
    if selected("-p", "reader", "--package=contracts", "--lib") != [lib, dependency]:
        raise AssertionError("a warm dependency did not become a selected root")
    if selected("-m", str(manifest), "--all-targets", "-Falternate") != [
        binary, ("bin", "contracts", True, ["cli"]),
        ("lib", "contracts", False, ["second"]),
        ("lib", "contracts", True, ["harness", "second"]),
    ]:
        raise AssertionError("library, binary and cfg(test) targets were merged")
    print("Checked independent models, Cargo roots, active features and test harnesses", flush=True)


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    env = rust_env(CARGO_TARGET_DIR=str(OUT / "build"))
    with tempfile.TemporaryDirectory(dir=OUT) as tmp:
        downstream(Path(tmp) / "downstream", env)
        repo = stage(Path(tmp))
        compiler = repo / "tests/differential/compiler"
        programs = repo / "experiments/expression-transforms/programs"
        fixtures = compiler / "fixtures"
        library = compiler / "registry/src/lib.rs"
        selectors = repo / "examples/contracts/src/selectors.rs"

        def unchanged(key):
            output = subprocess.check_output(["cargo", "run", "-q", "--offline", "--locked",
                                              "--manifest-path", "tests/Cargo.toml", "-p", "model-export", "--", key], cwd=repo, env=env)
            if json.loads(output) != json.loads((fixtures / f"{key}.json").read_text()):
                raise AssertionError(f"mutation changed the erased {key} descriptor")

        def reject(package, reason, *options):
            if "--module" not in options:
                result = subprocess.run([PROBE, package], cwd=repo, env=env, capture_output=True,
                                        text=True, timeout=240)
                if result.returncode != 101 or reason not in result.stderr:
                    raise AssertionError((reason, result.returncode, result.stderr[-1200:]))
                print("Rejected", reason, flush=True)
                return
            result = subprocess.run([CARGO_ALAYA, "check", "--manifest-path", "examples/laws/Cargo.toml",
                                     "--frozen", "-p", package, "--lib",
                                     "--message-format=json", *options],
                                    cwd=repo, env=env, capture_output=True, text=True, timeout=240)
            events = list(map(json.loads, result.stdout.splitlines()))
            diagnostics = [m["message"]["message"] for m in events
                           if m["reason"] == "compiler-message"]
            if result.returncode != 101 or reason not in "\n".join(diagnostics):
                raise AssertionError((reason, result.returncode, diagnostics, result.stderr[-1200:]))
            markers = [m for m in events if m["reason"] == "build-finished"]
            if markers != [{"reason": "build-finished", "success": False}] or events[-1] != markers[0]:
                raise AssertionError(("incorrect Cargo completion", markers))
            print("Rejected", reason, flush=True)

        # Two active modules share a short name only with the comparison
        # feature. Neither an ambiguous nor an inactive selection may pass.
        reject("laws", "ambiguous proof module lambda", "--features", "comparison", "--module", "lambda")
        reject("laws", "no active proof module casts::lambda", "--module", "casts::lambda")

        # Neither a Cargo dependency nor a serializer is a selected target.
        # This library must remain checkable even with a broken exporter package.
        with change(compiler / "model-export/src/main.rs", ("fn main()", 'compile_error!("unselected exporter"); fn main()')):
            subprocess.check_call([PROBE, "contracts"],
                                  cwd=repo, env=env)

        with change(library, ("integer: Declaration<i64>", "integer: Declaration<i32>"),
                    ("word: Declaration<i32>", "word: Declaration<i64>")):
            unchanged("models")
            reject("model-registry", "Rust model mismatch for integer")
        with change(library, ("field_loan: owned()", "field_loan: value()")):
            reject("model-registry", "models.json differs")
        with change(selectors, ("larger_mut as select_larger", "first as select_larger")):
            unchanged("selectors")
            reject("contracts", "dispatch.json differs")
        with change(selectors, ("input <= chosen", "chosen <= input")):
            reject("contracts", "selectors.json differs")
        with change(selectors, ("Self::accepts(b, result)", "Self::accepts(a, result)")):
            reject("contracts", "selectors.json differs")
        with change(selectors, ("maximum(a, b)", "maximum(b, a)")):
            reject("contracts", "changed argument or order")
        with change(selectors, ("maximum(a, b)", "{ let _ = maximum(a, b); a }")):
            reject("contracts", "expected to return the direct call result")
        with change(programs / "expressions/src/simplifier.rs", ("Const(0) => x", "Const(0) => Const(0)")):
            reject("expressions", "owned.json differs")
        with change(programs / "substitution/src/lib.rs", ("i == slot", "i != slot")):
            reject("substitution", "substitution.json differs")


if __name__ == "__main__":
    main()
