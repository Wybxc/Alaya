"""Build each proof from source, then compile its independently stated Lean target."""
import os
from pathlib import Path
import shutil
import tempfile

from tests.support.replay import CHECK, ELAB, ROOT, SOLVE, compile_rust, run

BOOKS = ROOT / "tests/integration/language"
EXTENDED = {
    "CaptureBook": ["recursion/at_use", "recursion/closure", "recursion/lemma", "recursion/package"],
    "CalculationBook": ["calculations", "two_steps/rows", "transport/chain"],
    "BranchBook": ["transport/local"],
    "DecisionBook": ["decision/bound", "decision/inferred"],
    "EnvironmentBook": ["environment/beta"],
    "FocusedBook": ["environment/focus"],
    "ReplacementBook": ["replacement/inline", "replacement/named"],
}


def source(name):
    return BOOKS / (name + ".rs")


def run_suite(folder, books):
    paths = [source(name) for group in books.values() for name in group]
    compile_rust(folder, paths)
    profile = folder / "profile.json"
    profile.write_text(run(CHECK, "catalog"))
    project = [ROOT / "examples/laws/.lake/build/bin/laws-proof", "--profile", "expressions"]
    expressions = folder / "expressions.json"
    expressions.write_text(run(*project, "catalog"))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(folder), os.environ["LEAN_PATH"]]))
    for module, names in books.items():
        for name in names:
            ir = folder / (name + ".json")
            ir.parent.mkdir(parents=True, exist_ok=True)
            basis = expressions if name.startswith("environment/") else profile
            ir.write_text(run(ELAB, basis, source(name)))
            if name == "recursion/closure":
                # The checker must reject a recursive call on the original input
                # even when it is hidden under a higher-order argument.
                text = source(name).read_text()
                circular = ir.with_name("circular.rs")
                circular.write_text(text.replace("reuse(tail, q, hq)", "reuse(xs, q, hq)"))
                ir.with_name("circular.json").write_text(run(ELAB, profile, circular))
            if name == "environment/focus":
                jobs = folder / "jobs.json"
                jobs.write_text(run(*project, "plan", ir))
                ir.with_name("answers.json").write_text(run(SOLVE, jobs))
        # Only interdependent modules share Lean imports. No committed JSON
        # or previous .olean is visible in this fresh directory.
        target = folder / (module + ".lean")
        shutil.copyfile(BOOKS / target.name, target)
        run("lean", "-R", folder, "-o", target.with_suffix(".olean"), target, env=env, cwd=folder)
        print("checked", module, flush=True)


def main():
    with tempfile.TemporaryDirectory(prefix="books-", dir=ROOT / "target") as folder:
        run_suite(Path(folder), EXTENDED)


if __name__ == "__main__":
    main()
