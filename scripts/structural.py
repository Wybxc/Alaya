"""The complete list proof, including both helper lemmas, runs without search."""
import json
import subprocess

from expressions import CHECK, ROOT, run
from witness import ELAB, HOST, direct, require

OUT = ROOT / "out/structural"
SOURCE = ROOT / "crates/examples/src/structural.rs"
FROZEN = ROOT / "proofs/structural/program.json"
TEXT = SOURCE.read_text()
PROFILE = OUT / "profile.json"


def lower(name, text, reject=None):
    path = OUT / (name + ".rs")
    path.write_text(text)
    raw = run(ELAB, PROFILE, path, reject=reject)
    if reject is None:
        program = OUT / (name + ".json")
        program.write_text(raw)
        return program


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    subprocess.run(["rustfmt", "--edition", "2024", "--check", SOURCE], check=True)
    PROFILE.write_text(run(CHECK, "catalog"))
    source = lower("source", TEXT)
    require(run(HOST, PROFILE, "structural") == FROZEN.read_text() == source.read_text(),
            "staging differs from installed structural proofs")
    plans = json.loads(run(CHECK, "plan", source))["plans"]
    require(all("assigned" in j for p in plans for j in p["jobs"]), "implicit proof request")
    reference = json.loads((ROOT / "proofs/fundamentals/program.json").read_text())
    actual = json.loads(source.read_text())
    for old, new in zip(reference["programs"], actual["programs"]):
        require(dict(old[1], id=old[1]["id"].replace("fundamentals::", "structural::")) == new[1],
                "different public law")
    checked = direct(source)
    require([p["required"] for p in checked] == [8, 10, 11], "lost an edge or an assertion")
    require(all("List.induction" in p["dependencies"] for p in checked)
            and "structural::append_assoc" in checked[1]["dependencies"]
            and "structural::reverse_append" in checked[2]["dependencies"],
            "structural dependency not checked")
    print("all 29 structural roots, including helper lemmas, replayed without search")
    run(CHECK, "--without", "List.reverse_cons", "plan", source,
        reject="permission: rule List.reverse_cons is not allowed")
    run(CHECK, "plan", lower("cycle", TEXT.replace("reverse_reverse(tail)", "reverse_reverse(xs)")),
        reject="decreases: structural::reverse_reverse")
    missing = TEXT[:TEXT.index("            Nil =>")] + TEXT[TEXT.index("            Cons(x, tail)"):]
    run(CHECK, "plan", lower("missing", missing), reject="coverage: expected all cases")
    lower("mistyped", TEXT.replace("let ih = reverse_reverse", "let ih: proof!(False) = reverse_reverse"),
          "recursive binding has a different result type")
    # Corrupt the first theorem so this does not depend on timeout behavior
    # of the larger examples. The selected row must still be consumed.
    direct(lower("wrong", TEXT.replace("cons(x)), ih", "cons(x)), Eq::refl(tail)", 1)),
           "target mismatch")


if __name__ == "__main__":
    main()
