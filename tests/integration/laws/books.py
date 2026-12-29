"""Tie the authored Rust proofs to the exact inputs installed by Lean."""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
import tempfile

from tests.support.replay import ROOT, ELAB, SOLVE
from tests.support.staging import rust_env

CHECK = ROOT / "examples/laws/.lake/build/bin/laws-proof"


def run(*args, reject=None, env=None):
    result = subprocess.run(args, cwd=ROOT, env=env, capture_output=True, text=True, timeout=300)
    message = result.stdout + result.stderr
    if "PANIC at" in message or result.returncode != (1 if reject is not None else 0):
        raise RuntimeError((args, result.returncode, result.stdout[-900:], result.stderr[-900:]))
    if reject is not None and reject not in message:
        raise AssertionError((args, reject, message[:600]))
    return result.stdout


@dataclass(frozen=True)
class Book:
    name: str
    profile: str
    program: str
    quoted: str = ""
    evidence: str = ""
    module: bool = False
    without: tuple = ()
    comparison: bool = False
    target: str = ""


# This registry belongs to the fixed acceptance cases, never to the Cargo driver.
BOOKS = {item: Book(**info) for item, info in
         json.loads((Path(__file__).with_name("books.json")).read_text()).items()}
DEFAULT = tuple(b for b in BOOKS.values() if not b.comparison)
[COMPARISON] = [b for b in BOOKS.values() if b.comparison]
RUNTIME = {b.name: b for b in DEFAULT if b.quoted}


def build(book, work, compiled):
    profile = work / (book.profile + ".json")
    flags = ["--profile", book.profile]
    for rule in book.without:
        flags.extend(["--without", rule])
    if not profile.exists():
        profile.write_text(run(CHECK, *flags, "catalog"))
    src = work / (book.name + ".rs")
    src.write_text(compiled[book.name])
    program = work / (book.name + ".program.json")
    program.write_text(run(ELAB, profile, src))
    artifacts = {book.program: program.read_text()}
    if book.quoted:
        # The installed Lean theorem reads this text independently and
        # checks it against the closed author's program.
        mode = ["--module"] if book.module else []
        artifacts[book.quoted] = run(CHECK, *flags, "closed-source", *mode, program)
    elif book.evidence:
        jobs = work / (book.name + ".jobs.json")
        jobs.write_text(run(CHECK, *flags, "plan", program))
        artifacts[book.evidence] = run(SOLVE, jobs)
    return artifacts


def controls(work, compiled):
    def mutate(profile, name, old, new, error=None):
        text = compiled[name]
        if old not in text:
            raise AssertionError(f"missing control in {name} for {old}")
        bad = work / "bad.rs"
        bad.write_text(text.replace(old, new, 1))
        return run(ELAB, work / (profile + ".json"), bad, reject=error)

    # Proof facts in the zero branch must not be visible in the other arm.
    mutate("zero", "smart_add", "Expr::keep_add(other)", "Expr::keep_add(vanished)",
           "unknown local evidence vanished")
    for book, rule in [(RUNTIME["smart_add"], "Expr.drop_zero"), (RUNTIME["simplify_law"], "Expr.eval_smartAdd"),
                       (RUNTIME["substitution_law"], "Expr.subst_var")]:
        run(CHECK, "--profile", book.profile, "--without", rule, "plan", ROOT / book.program,
            reject=f"rule {rule} is not allowed")
    # The lifted substitutions and branch evidence are independently scoped.
    mutate("stlc", "transport", "app.rewrite(shape)", "app.rewrite(redex)",
           "unknown local evidence redex")
    mutate("stlc", "transport", "shape, arrow", "arrow, shape", "next change")
    # A helper must be checked before a client is allowed to use it.
    book = json.loads((ROOT / RUNTIME["substitution_law"].program).read_text())
    book["programs"].reverse()
    before = work / "forward.json"
    before.write_text(json.dumps(book))
    run(CHECK, "--profile", "substitution", "plan", before, reject="eval_with")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate review inputs for a source edit")
    parser.add_argument("--comparison", action="store_true", help="check only the cast-based typing variant")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="books-") as folder:
        work = Path(folder)
        books = (COMPARISON,) if args.comparison else DEFAULT
        options = ["--features", "comparison"] if args.comparison else []
        [report] = json.loads(run("cargo", "alaya", "inspect", "--manifest-path", "examples/laws/Cargo.toml",
                                "--locked", "-p", "laws",
                                "--lib", *options, env=rust_env()))["targets"]
        # File names and layout can change. The active rustc identities and
        # their interpreted profiles must still match the installed targets.
        compiled = {}
        # The independent expression induction target is checked alongside
        # the list induction target by tests.integration.language.books.
        [induction] = [b for b in report["books"] if b["item"] == "laws::induction::BOOK"]
        for src in report["books"]:
            if src is induction:
                continue
            entry = BOOKS.get(src["item"])
            if not entry or entry.name in compiled:
                raise ValueError(f"unexpected or ambiguous module {src['item']}")
            if src["definitions"]:
                raise ValueError(f"{src['item']} imports definitions outside its installed profile")
            compiled[entry.name] = src["text"]
        expected = {b.name for b in DEFAULT}
        if args.comparison:
            expected.add(COMPARISON.name)
        if compiled.keys() != expected:
            raise ValueError(f"compiled proof coverage differs by {compiled.keys() ^ expected}")
        artifacts = {}
        for book in books:
            artifacts.update(build(book, work, compiled))
        for path, data in artifacts.items():
            target = ROOT / path
            if target.is_file():
                old = target.read_text()
                if old == data or (path.endswith(".json") and json.loads(old) == json.loads(data)):
                    continue
            if not args.write:
                raise AssertionError(f"{path} differs from its author source, regenerate with --write")
            target.write_text(data)
            print("updated", path)
        if args.comparison:
            for cast in ("Typing.cast_term", "Typing.cast_type"):
                run(CHECK, "--profile", "stlc", "--without", cast, "plan",
                    ROOT / COMPARISON.program, reject=f"rule {cast} is not allowed")
        else:
            controls(work, compiled)
    print("Checked authored programs and review inputs for", ", ".join(b.name for b in books))


if __name__ == "__main__":
    main()
