"""Build each proof from source, then compile its independently stated Lean target."""
import argparse
import os
from pathlib import Path
import shutil
import tempfile

from replay import CHECK, ELAB, ROOT, SOLVE, compile_rust, run

BOOKS = ROOT / "tests/language"
CORE = {
    "FunctionBook": ["values", "functions"],
    "Steps": ["steps"],
    "NestingBook": ["nesting"],
    "StructuralBook": ["structural"],
    "InductionBook": ["induction"],
}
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
    return (ROOT / "rust/alaya/tests/books" if name == "values" else BOOKS) / (name + ".rs")


def run_suite(folder, books):
    paths = [source(name) for group in books.values() for name in group]
    compile_rust(folder, paths)
    profile = folder / "profile.json"
    profile.write_text(run(CHECK, "catalog"))
    limited = folder / "limited.json"
    limited.write_text(run(CHECK, "--without", "Eq.trans", "catalog"))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(folder), os.environ["LEAN_PATH"]]))
    for module, names in books.items():
        for name in names:
            ir = folder / (name + ".json")
            ir.parent.mkdir(parents=True, exist_ok=True)
            ir.write_text(run(ELAB, limited if name == "values" else profile, source(name)))
            if name == "recursion/closure":
                # The checker must reject a recursive call on the original input
                # even when it is hidden under a higher-order argument.
                text = source(name).read_text()
                circular = ir.with_name("circular.rs")
                circular.write_text(text.replace("reuse(tail, q, hq)", "reuse(xs, q, hq)"))
                ir.with_name("circular.json").write_text(run(ELAB, profile, circular))
            if name == "environment/focus":
                jobs = folder / "jobs.json"
                jobs.write_text(run(CHECK, "plan", ir))
                ir.with_name("answers.json").write_text(run(SOLVE, jobs))
        # Only interdependent modules share Lean imports. No committed JSON
        # or previous .olean is visible in this fresh directory.
        target = folder / (module + ".lean")
        shutil.copyfile(BOOKS / target.name, target)
        run("lean", "-R", folder, "-o", target.with_suffix(".olean"), target, env=env, cwd=folder)
        print("checked", module, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true", help="run the complementary review experiments")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="books-", dir=ROOT / "target") as folder:
        run_suite(Path(folder), EXTENDED if args.extended else CORE)


if __name__ == "__main__":
    main()
