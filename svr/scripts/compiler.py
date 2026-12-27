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


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    env = rust_env(CARGO_TARGET_DIR=str(OUT / "build"))
    with tempfile.TemporaryDirectory(dir=OUT) as tmp:
        repo = stage(Path(tmp))
        fixtures = repo / "fixtures"
        fixtures.mkdir()
        for key in ("models", "selectors", "dispatch", "m2/owned", "transform/substitution"):
            dest = fixtures / f"{key}.json"
            dest.parent.mkdir(exist_ok=True)
            shutil.copyfile(WORKSPACE / "svr/fixtures" / f"{key}.json", dest)
        spec = repo / "crates/spec/src"
        library = spec / "lib.rs"
        selectors = spec / "selectors.rs"

        def unchanged(key):
            output = subprocess.check_output(["cargo", "run", "-q", "--offline", "--locked",
                                              "-p", "svr-spec", "--", key], cwd=repo, env=env)
            if json.loads(output) != json.loads((fixtures / f"{key}.json").read_text()):
                raise AssertionError(f"mutation changed the erased {key} descriptor")

        def reject(package, reason):
            result = subprocess.run([CARGO_ALAYA, "check", "--offline", "-p", package, "--lib"],
                                    cwd=repo, env=env, capture_output=True, text=True, timeout=240)
            if result.returncode != 1 or reason not in result.stderr:
                raise AssertionError((reason, result.returncode, result.stderr[-1200:]))
            print("Rejected", reason, flush=True)

        with change(library, ("integer: Declaration<i64>", "integer: Declaration<i32>"),
                    ("word: Declaration<i32>", "word: Declaration<i64>")):
            unchanged("models")
            reject("svr-spec", "Rust model mismatch for integer")
        with change(selectors, ("larger_mut as select_larger", "first as select_larger")):
            unchanged("selectors")
            reject("svr-spec", "dispatch.json differs")
        with change(selectors, ("maximum(a, b)", "maximum(b, a)")):
            reject("svr-spec", "changed argument or order")
        with change(selectors, ("maximum(a, b)", "{ let _ = maximum(a, b); a }")):
            reject("svr-spec", "expected to return the direct call result")
        with change(repo / "crates/runtime/src/simplifier.rs", ("Const(0) => x", "Const(0) => Const(0)")):
            reject("svr-runtime", "owned.json differs")
        with change(repo / "crates/transform/src/lib.rs", ("i == slot", "i != slot")):
            reject("svr-transform", "substitution.json differs")


if __name__ == "__main__":
    main()
