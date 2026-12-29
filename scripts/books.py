"""Compare the current Rust proofs with independently stated Lean targets."""
import fcntl
import json
from pathlib import Path
import subprocess
import tempfile

from replay import CHECK, ELAB, ROOT, run


# Keep this mapping out of the Cargo driver. Let Lake track the individual
# inputs so an incremental acceptance run replays only the changed books.
TARGETS = ["FunctionBook", "Steps", "NestingBook", "StructuralBook", "InductionBook"]
MODULES = {"compare": "values", "functions": "functions", "steps": "steps",
           "nesting": "nesting", "structural": "structural", "induction": "induction"}


def main():
    directory = ROOT / "target/alaya/books"
    directory.mkdir(parents=True, exist_ok=True)
    with (directory / ".lock").open("a") as lock, tempfile.TemporaryDirectory() as tmp:
        fcntl.flock(lock, fcntl.LOCK_EX)
        output = run("cargo", "alaya", "inspect", "--locked", "-p", "proofs", "--lib")
        [target] = json.loads(output)["targets"]
        books = {b["module"]: b for b in target["books"]}
        if books.keys() != MODULES.keys() or len(books) != len(target["books"]):
            raise ValueError(f"unexpected proof modules: {list(books)}")
        for key, file in MODULES.items():
            book = books[key]
            if book["item"] != f"proofs::{key}::BOOK" or book["definitions"]:
                raise ValueError(f"unexpected proof inputs for {key}")
            flags = ["--without", "Eq.trans"] if key == "compare" else []
            checker = CHECK
            if key == "induction":
                checker = CHECK.with_name("svr-proof")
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
        subprocess.run(["lake", "build", *TARGETS], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
