"""Compare application congruence with its explicit derivation, including every helper."""
import json
import re

from expressions import CHECK, ROOT, run
from witness import ELAB, direct, require

OUT = ROOT / "out/styles/congruence"
PROFILE = OUT / "profile.json"
SOLVE = ROOT / "target/debug/svr-solve"
MINI = ROOT / "crates/proof/tests/fixtures/congruence.rs"


def without_sites(text):
    # Span-derived names are private. Keep distinct names distinct and
    # replace every use, including in the assembly and the claim IDs.
    names = {}

    def rename(m):
        return names.setdefault(m[0], f"§{m[1]}_{len(names)}")

    plans = json.loads(re.sub(r"§(block|pair)_\d+_\d+", rename, text))["plans"]
    for p in plans:
        for j in p["jobs"]:
            j.pop("site")
    return plans


def normalized_plans(path):
    data = without_sites(run(CHECK, "plan", path))
    require(all("assigned" in j for p in data for j in p["jobs"]),
            "unexpected automation in a closed comparison")
    return data


def compare(source, stage):
    run("rustfmt", "--check", "--edition", "2024", source)
    stage(source, OUT)
    lifted = OUT / (source.stem + ".json")
    lifted.write_text(run(ELAB, PROFILE, source))
    installed = ROOT / f"proofs/{source.stem}/program.json"
    before, after = (json.loads(path.read_text()) for path in (installed, lifted))
    require(before["module"] == after["module"] and before["exports"] == after["exports"]
            and [p[1] for p in before["programs"]] == [p[1] for p in after["programs"]],
            "the public interface or a helper changed")
    require(normalized_plans(installed) == normalized_plans(lifted),
            "a claim, permission, reason or assembly instruction changed")
    counts = {"structural": [8, 10, 11], "induction": [14, 17]}
    proofs = direct(lifted, timeout=480)
    require([p["required"] for p in proofs] == counts[source.stem], "lost a requirement")
    print(source.stem, "same explicit evidence for", sum(counts[source.stem]), "roots")


def variant(name, old, new, reject=None, source=MINI):
    text = source.read_text()
    require(old in text, "stale mutation " + name)
    path = OUT / (name + ".rs")
    path.write_text(text.replace(old, new, 1))
    value = run(ELAB, PROFILE, path, reject=reject)
    if reject is None:
        program = path.with_suffix(".json")
        program.write_text(value)
        return program


def controls(stage):
    run("rustfmt", "--check", "--edition", "2024", MINI)
    stage(MINI, OUT)
    pair = "Eq::lift(ab, ab)"
    positive = variant("positive", pair, pair)
    require(all(not p["dependencies"] for p in direct(positive)),
            "congruence introduced a theorem dependency")
    for name, reason, error in [
            ("extra", "ab, ab, ab", "unused equality proof"),
            ("missing", "ab", "missing equality proof"),
            ("reverse", "ab, Eq::symm(ab)", "next change in this direction"),
            ("unused", "Eq::refl(a), ab", "next change in this direction"),
            ("none", "", "at least one equality proof"),
            ("hole", "auto(), ab", "give this equality a type"),
            ("not_equality", "And::intro(ab, ab), ab", "expected an equality proof")]:
        variant(name, pair, f"Eq::lift({reason})", error)
    source = ROOT / "corpus/congruence/induction.rs"
    variant("permutation", "Eq::lift(left, right)", "Eq::lift(right, left)",
            "next change in this direction", source)
    variant("sibling", "Eq::lift(excluded)", "Eq::lift(included)",
            "scope: unknown local evidence included", source)
    # The candidate's inferred endpoints fit. Its two internal premises
    # do not. A successful general proof of the same goal is already known.
    direct(variant("bad_inner", pair, "Eq::lift(Eq::trans(ab, ab), ab)"), "transitivity")
    restricted = variant("deny", pair, "#[using()] return " + pair)
    run(CHECK, "plan", restricted, reject="unavailable or ambiguous evidence ab")
    typed = variant("typed", pair, "Eq::lift(hole(a == b), ab)")
    direct(typed, "unfilled hole")
    requests = OUT / "typed.jobs.json"
    requests.write_text(run(CHECK, "plan", typed))
    [gap] = json.loads(requests.read_text())["plans"][0]["jobs"]
    require(gap["role"] == "hole" and gap["claim"]["target"] == gap["claim"]["hypotheses"][0],
            "the open job must be precisely the supplied equality")
    reply = OUT / "typed.reply.json"
    reply.write_text(run(SOLVE, requests))
    require(json.loads(run(CHECK, "check", typed, reply))["ok"], "failed to replay the typed hole")
    print("one reason per changed occurrence, including under a binder")


def check(entries, stage):
    OUT.mkdir(exist_ok=True, parents=True)
    PROFILE.write_text(run(CHECK, "catalog"))
    controls(stage)
    for source, mode in entries:
        require(mode == "closed", "lifting comparisons must be fully explicit")
        compare(source, stage)
