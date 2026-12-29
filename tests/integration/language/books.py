"""Compare the current Rust proofs with independently stated Lean targets."""
import fcntl
import json
from pathlib import Path
import subprocess
import tempfile

from tests.support.replay import CHECK, ELAB, ROOT, run
from tests.support.staging import rust_env


# Keep this mapping out of the Cargo driver. Let Lake track the individual
# inputs so an incremental acceptance run replays only the changed books.
TARGETS = ["FunctionBook", "Steps", "NestingBook", "StructuralBook", "InductionBook"]
MODULES = {"compare": "values", "functions": "functions", "steps": "steps",
           "nesting": "nesting", "structural": "structural", "induction": "induction"}


def inspect(package):
    output = run("cargo", "alaya", "inspect", "--manifest-path", f"examples/{package}/Cargo.toml",
                 "--locked", "-p", package, "--lib", env=rust_env())
    [target] = json.loads(output)["targets"]
    return target["books"]


def main():
    directory = ROOT / "target/alaya/books"
    directory.mkdir(parents=True, exist_ok=True)
    with (directory / ".lock").open("a") as lock, tempfile.TemporaryDirectory() as tmp:
        fcntl.flock(lock, fcntl.LOCK_EX)
        active = inspect("proofs")
        books = {b["module"]: b for b in active}
        if books.keys() != MODULES.keys() or len(books) != len(active):
            raise ValueError(f"unexpected proof modules: {list(books)}")
        # The list theorem uses the standard checker. The expression theorem
        # uses the project's explicitly declared interpretation.
        [expressions] = [b for b in inspect("laws") if b["module"] == "induction"]
        cases = [("proofs", books[key], file) for key, file in MODULES.items()]
        cases.append(("laws", expressions, "expression-induction"))
        for package, book, file in cases:
            key = book["module"]
            if book["item"] != f"{package}::{key}::BOOK" or book["definitions"]:
                raise ValueError(f"unexpected proof inputs for {key}")
            flags = ["--without", "Eq.trans"] if key == "compare" else []
            checker = CHECK
            if package == "laws":
                checker = ROOT / "examples/laws/.lake/build/bin/laws-proof"
                flags = ["--profile", "expressions"]
            catalog = Path(tmp) / (file + ".json" if flags else "standard.json")
            if not catalog.exists():
                catalog.write_text(run(checker, *flags, "catalog"))
            src = Path(tmp) / f"{file}.rs"
            src.write_text(book["text"])
            data = run(ELAB, catalog, src)
            dest = directory / f"{file}.json"
            if not dest.is_file() or dest.read_text() != data:
                temp = dest.with_suffix(".tmp")
                temp.write_text(data)
                temp.replace(dest)
        subprocess.run(["lake", "-d", "tests", "build", *TARGETS], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
