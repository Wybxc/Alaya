"""Recovery of expected equalities inside a selected congruence proof."""
import json
import subprocess

from expressions import CHECK, ROOT, run
from lifting import normalized_plans
from witness import ELAB, direct, require

SRC = ROOT / "crates/proof/tests/fixtures/placement.rs"
SOLVE = ROOT / "target/debug/svr-solve"


def term(t):
    if t[0] == "var":
        return ["b", "a", "f"][t[1]]
    require(t[0] == "app" and t[1][:2] == ["app", ["var", 2]], t)
    return f"f({term(t[1][2])}, {term(t[2])})"


def observe(program):
    """Read the actual assigned equalities, keeping the order of all payloads."""
    [(_, decl, block)] = program["programs"]
    known = dict(decl["requires"])
    [proof] = block["ret"][2][2]
    steps = []
    for _, _, head, _ in proof["lets"]:
        if isinstance(head, dict) and "local_fact" in head:
            source = head["local_fact"]
            eq = known[source]
        elif isinstance(head, dict) and "hole" in head:
            source = "auto()"
            eq = head["hole"]
        else:
            require(head == "congr" or isinstance(head, dict) and "refl" in head, head)
            continue
        require(eq[0] == "app" and eq[1][0] == "app" and eq[1][1][:2] == ["const", "Eq"], eq)
        steps.append([source, [eq[1][2], eq[2]]])
    return steps


def differential(folder, profile):
    # Fully typed lists use the original reader. Here at least one operand
    # needs an expected equality, so the compressed loop is exercised.
    suite = json.loads(run("lean", "--run", ROOT / "scripts/PlacementOracle.lean"))
    counts = {"none": 0, "one": 0, "many": 0}
    messages = {"none": "no ordered placement in Eq::lift", "many": "ambiguous change in Eq::lift"}
    source = folder / "probe.rs"
    for index, (left, right, args, expected) in enumerate(suite):
        source.write_text(f"""#[svr_proof::module]
pub mod probe {{
    pub fn congruence<A>(f: fn(A, A) -> A, a: A, b: A,
        ab: proof!(a == b), ba: proof!(b == a)) -> proof!({term(left)} == {term(right)}) {{
        Eq::lift({", ".join(args)})
    }}
}}
""")
        result = subprocess.run([ELAB, profile, source], capture_output=True, text=True,
                                cwd=ROOT, timeout=15)
        if isinstance(expected, str):
            require(result.returncode == 1 and messages[expected] in result.stdout + result.stderr,
                    (index, source.read_text(), expected, result.returncode, result.stderr[:400]))
            counts[expected] += 1
            continue

        require(result.returncode == 0, (index, source.read_text(), result.stderr[:400]))
        assigned = observe(json.loads(result.stdout))
        require(assigned == expected, (index, source.read_text(), assigned, expected))
        # Separate modules keep equal targets from becoming each other's
        # dependencies. Every auto must remain a request for evidence.
        program = folder / f"probe_{index}.json"
        program.write_text(result.stdout)
        [plan] = json.loads(run(CHECK, "plan", program))["plans"]
        targets = [pair for why, pair in expected if why == "auto()"]
        jobs = plan["jobs"]
        require(targets and len(jobs) == len(targets), (plan, targets))
        for job, pair in zip(jobs, targets):
            goal = job["claim"]["target"]
            require(job["role"] == "hole" and "assigned" not in job and
                    goal[0] == "app" and goal[1][0] == "app" and
                    goal[1][1][:2] == ["const", "Eq"] and
                    [goal[1][2], goal[2]] == pair, (job, pair))
        direct(program, "/hole0: unfilled hole")
        counts["one"] += 1
    require(counts == {"none": 216, "one": 14, "many": 20}, counts)
    print("Rust placements agree with Lean enumeration", counts)


def check(folder, profile, stage):
    differential(folder, profile)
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
