"""The same filter bound with the case split in three different places."""
import json

from expressions import CHECK, ROOT, run
from lifting import without_sites
from witness import ELAB, direct, require

SOURCE = ROOT / "corpus/decision/inferred.rs"
FROZEN = ROOT / "proofs/decision"


def check(folder, profile):
    def plan(name):
        [p] = without_sites((folder / (name + ".jobs.json")).read_text())
        return p

    full = plan("bound")
    require((folder / "inferred.jobs.json").read_bytes() == (folder / "bound.jobs.json").read_bytes(),
            "recovering arguments changed a judgment, permission, evidence step or assembly")
    for style in ("row", "bound", "lemma", "inferred", "hole"):
        p = plan(style)
        jobs = p["jobs"]
        count = 16 if style in ("row", "lemma") else 17
        require(len(jobs) == count and p["claim"]["target"] == full["claim"]["target"],
                "missing comparison or different type")
        for decision, other in [("included", "excluded"), ("excluded", "included")]:
            arm = [j for j in jobs if decision in j["facts"]]
            require(len(arm) == (5 if decision == "included" else 4) and
                    all(other not in j["facts"] and "ih" in j["facts"] for j in arm),
                    "a branch lost its induction hypothesis or saw the opposite decision")
        require(all({"included", "excluded"}.isdisjoint(j["facts"]) for j in jobs[12:]),
                "the decision was visible outside the branch")
        if style in ("inferred", "bound"):
            path = style + ".json"
            require((FROZEN / path).read_bytes() == (folder / path).read_bytes(),
                    "the staged program differs from the installed one")

    closed, opened = plan("inferred"), plan("hole")
    require(closed["assembly"] == opened["assembly"] and closed["claim"] == opened["claim"] and
            closed["jobs"][:15] == opened["jobs"][:15] and closed["jobs"][16:] == opened["jobs"][16:],
            "the local request changed the enclosing proof")
    step, gap = closed["jobs"][15], opened["jobs"][15]
    target = step["claim"]["target"]
    require(gap["role"] == "hole" and gap["facts"] == step["facts"] and
            gap["claim"]["target"] == [target[0], [target[1][0], target[1][1], target[2]], target[1][2]]
            and set(gap["claim"]["allowed"]) <= set(step["claim"]["allowed"]),
            "the reason under symmetry must be proved in the opposite direction")

    text = SOURCE.read_text()

    def change(label, old, new, error=None):
        require(text.count(old) == 1, "stale test " + label)
        path = folder / (label + ".rs")
        path.write_text(text.replace(old, new))
        ir = run(ELAB, profile, path, reject=error)
        if error is None:
            program = path.with_suffix(".json")
            program.write_text(ir)
            return program

    change("sibling", "Eq::lift(excluded)", "Eq::lift(included)", "unknown local evidence included")
    change("leak", "=> bound;", "=> included;", "unknown local evidence included")
    change("wrong_branch", "Bool::cases_false()", "Bool::cases_true()", "no matching change")
    change("wrong_rule", "Nat::le_step(ih)", "Nat::succ_le_succ(ih)", "incompatible proposition shapes")
    change("reverse", "Eq::symm(List::length_cons())", "List::length_cons()",
           "incompatible proposition shapes")
    split = "length(filter(keep, xs)) == length(selected)"
    direct(change("denied", split, "#[using()] " + split), "rule List.filter_cons is not allowed")
    direct(change("hidden", "let bound:", "#[using(ih)] let bound:"), "Eq.trans outside")
    removed = text[text.index("                    #[given(excluded)]"):text.index("                };\n                calc!")]
    direct(change("missing", removed, ""), "expected all cases of Bool")
    print("same 17 judgments and proofs with and without the seven argument lists")
