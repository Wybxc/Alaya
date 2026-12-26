"""Recovery of expected equalities inside a selected congruence proof."""
import json

from expressions import CHECK, ROOT, run
from lifting import normalized_plans
from witness import ELAB, direct, require

SRC = ROOT / "crates/proof/tests/fixtures/placement.rs"
SOLVE = ROOT / "target/debug/svr-solve"


def check(folder, profile, stage):
    run("rustfmt", "--check", "--edition", "2024", SRC)
    stage(SRC, folder)
    original = SRC.read_text()

    def variant(name, *edits, reject=None):
        text = original
        for before, after in edits:
            require(text.count(before) == 1, "stale placement edit " + before)
            text = text.replace(before, after)
        source = folder / ("place_" + name + ".rs")
        source.write_text(text)
        raw = run(ELAB, profile, source, reject=reject)
        if reject is None:
            program = source.with_suffix(".json")
            program.write_text(raw)
            return program

    placed = variant("source")
    explicit = variant("explicit", ("step()", "step(i)"), ("copy(ab)", "copy(a, b, ab)"))
    require(normalized_plans(placed) == normalized_plans(explicit),
            "recovering a bound value changed a certificate, claim or permission")
    for candidate in (placed, explicit):
        proofs = direct(candidate)
        require([p["required"] for p in proofs] == [1, 2, 1] and
                all(not set(p["dependencies"]) - {"proof.cut"} for p in proofs),
                "unexpected lemma or missing reason")
    single = "ab, { ab }"
    ambiguous = "ambiguous change in Eq::lift"
    variant("first", (single, "auto(), ab"), reject=ambiguous)
    variant("either", ("copy(ab)", "copy(auto())"), reject=ambiguous)
    variant("reversed", ("copy(ab)", "copy(b, a, ab)"), reject="next change in this direction")
    variant("other", ("step()", "Eq::symm(step())"), reject="no matching change in Eq::lift")
    variant("escaped", (single, "{ let private_eq = ab; private_eq }, private_eq"),
            reject="unknown local evidence private_eq")
    direct(variant("denied", ("|i| Eq::lift(step())", "#[using()] return |i| Eq::lift(step());")),
           "unavailable or ambiguous evidence step")
    direct(variant("typed", (single, "proof!(a == b, { ab }), ab")))
    direct(variant("bad_typed", (single, "proof!(a == b, { Eq::symm(ab) }), ab")),
           "conclusion: target mismatch")
    direct(variant("bad_block", (single, "ab, { Eq::trans(ab, ab) }")), "transitivity: endpoints differ")

    for name, change in [
            ("second", (single, "ab, auto()")),
            ("partial", ("copy(ab)", "copy(a, infer(), auto())")),
    ]:
        program = variant(name, change)
        direct(program, "/hole0: unfilled hole")
        plan = program.with_suffix(".jobs.json")
        plan.write_text(run(CHECK, "plan", program))
        jobs = [j for p in json.loads(plan.read_text())["plans"] for j in p["jobs"]]
        [request] = [j for j in jobs if "assigned" not in j]
        claim = request["claim"]
        require(request["role"] == "hole" and
                claim["target"] == claim["hypotheses"][request["facts"].index("ab")],
                "a value constraint must leave exactly the local equality open")
        answers = program.with_suffix(".answers.json")
        answers.write_text(run(SOLVE, plan))
        require(json.loads(run(CHECK, "check", program, answers))["ok"],
                "failed to replay a uniquely located hole")
    print("checked ordered placements, binder weakening, explicit blocks and two local holes")
