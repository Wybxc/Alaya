"""Downstream ordered words and overlapping outcomes, with the ordinary profile."""
import json
from pathlib import Path
import shutil
import tempfile

from tests.support.replay import CHECK, ELAB, ROOT, KernelBatch, require, run
from tests.support.staging import rust_env


PROJECT = ROOT / "examples/proofs"


def replay(work):
    log = run(ROOT / "target/debug/cargo-alaya", "build", "--offline", "--locked",
              "--no-search", "--deny-unverified", "--message-format=json",
              "--example", "judgments", cwd=PROJECT, env=rust_env())
    books = {}
    for event in map(json.loads, log.splitlines()):
        if event["reason"] != "alaya-artifact":
            continue
        path = Path(event["filename"])
        if "interfaces" not in path.parts:
            continue
        [unit] = json.loads(path.read_text())["modules"]
        name = unit["program"]["module"]
        require(unit["evidence"] is None and len(unit["program"]["programs"]) == 2, name)
        shutil.copyfile(path, work / f"{name}.json")
        books[name] = unit
    require(set(books) == {"ordered", "outcomes"}, books)
    script = work / "Judgments.lean"
    shutil.copyfile(Path(__file__).with_name(script.name), script)
    run("lean", "-R", work, script)
    return books


FAILURES = [
    ("ordered", "proof!(framed(left, right, q, word))",
     "proof!(framed(right, left, q, word))",
     "target mismatch"),
    ("ordered", "step(body, valid)", "step(word, valid)",
     "application: wrong premise"),
    ("ordered", "first(x, mode, h)", "second(x, mode, h)",
     "application: wrong premise"),
    ("ordered", "unfold(packet)", "unfold(step)",
     "expected a fully applied"),
    ("ordered", "fold((body, (shape, result)))", "fold((word, (shape, result)))",
     "target mismatch"),
    ("outcomes", "let second = |v: A| v == y;", "let second = |v: A| v == x;",
     "different normal forms"),
    ("outcomes", "fold(Eq::refl(first))", "fold(Eq::refl(second))",
     "different normal forms"),
    ("outcomes", "v == x || v == y;", "v == x;",
     "different normal forms"),
    ("outcomes", "Right(b) => b", "Right(b) => known",
     "target mismatch"),
    ("outcomes", "imply(out(r), |h| Or::left(h))", "imply(out(r), |h| h)",
     "different normal forms"),
    ("outcomes", "Exists(|right:", "let ignored = out; Exists(|right:",
     "expected a single mathematical expression"),
]


def reject(work, books):
    catalog = work / "catalog.json"
    catalog.write_text(run(CHECK, "catalog"))
    text = (PROJECT / "examples/judgments.rs").read_text()
    sources = {m.split()[2]: "#[alaya::module]" + m for m in text.split("#[alaya::module]")[1:]}
    batch = KernelBatch()

    def submit(name, source, reason=None):
        # Rebuild the source against the exact published definitions. No search
        # evidence is present in the original archive or added by this test.
        unit = dict(books[name], program=json.loads(run(ELAB, catalog, source)))
        # Publish modified conclusions too, so even a proposed exchange law
        # reaches proof checking rather than failing an interface comparison.
        laws = [law for _, law, _ in unit["program"]["programs"]]
        unit["interface"] = dict(unit["interface"], laws=laws)
        path = source.with_suffix(".archive.json")
        path.write_text(json.dumps({"format": "alaya/archive/1", "modules": [unit]}))
        batch.add("check-archive", path, reject=reason)

    for name, body in sources.items():
        source = work / f"{name}.rs"
        source.write_text(body)
        submit(name, source)
    for i, (name, before, after, reason) in enumerate(FAILURES):
        require(before in sources[name], before)
        source = work / f"{i}.rs"
        source.write_text(sources[name].replace(before, after, 1))
        if reason.startswith("expected"):
            run(ELAB, catalog, source, reject=reason)
            continue
        submit(name, source, reason)
    batch.check(work)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as folder:
        work = Path(folder)
        reject(work, replay(work))
    print("Checked order, branch alternatives and overlapping outcomes without BI.")
