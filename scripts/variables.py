"""Compare induction with explicit inputs, lexical forwarding and type matching."""
import json

from closed import closed_process
from expressions import CHECK, QUOTE, ROOT, run
from recursion import invocations
from witness import ELAB, HOST, require

FIX = ROOT / "proofs/substitution_law"
FLAGS = ("--profile", "substitution")
SOURCE = ROOT / "crates/examples/src/substitution_law.rs"
HELPER = "substitution::eval_with"
LAW = "substitution::eval_subst"
RULES = {"Eq.trans", "Expr.induction", "proof.cut"} | {
    f"Expr.{op}_{case}" for case in ("const", "var", "add", "mul") for op in ("eval", "subst")
}


def dependencies(style, proofs):
    helper, public = proofs
    require(helper["theorem"] == HELPER and not helper["exported"]
            and helper["required"] == (22 if style == "named" else 26)
            and set(helper["dependencies"]) == RULES, (style, helper))
    require(public["theorem"] == LAW and public["exported"]
            and public["required"] == 1 and public["dependencies"] == [HELPER], (style, public))


def check(folder, profile):
    verify_forwarding((FIX / "program.json").read_bytes())
    verify_jobs(folder, profile)
    verify_replay(folder)
    verify_mutations(folder, profile)


def verify_forwarding(fixed):
    # De Bruijn indices at each invocation are counted past left, right
    # and the two constructor fields. The hidden run is s, env, mapped.
    calls = list(invocations(json.loads(fixed)))
    require(len(calls) == 4, "expected both children of both binary cases")
    for call, child in zip(calls, [3, 2, 3, 2]):
        args = [["var", i] for i in [child, 6, 5, 4]]
        require(call[1:3] == ["§induction", [HELPER, [], args]],
                f"wrong recursive subject or forwarded parameter {call[2]}")
        solver, policy, [premise] = call[3]
        require((solver, policy) == ("auto", "linked")
                and premise["lets"] == [["_step0", None, {"local_fact": "variables"}, []]]
                and premise["result"] == "_step0" and not premise["binders"],
                "changed proof argument or policy")


def verify_jobs(folder, profile):
    def jobs(name):
        return json.loads((folder / (name + ".jobs.json")).read_text())["plans"]

    require({r["id"] for r in json.loads(profile.read_text())["catalog"]["rules"]} == RULES,
            "unexpected rule pool for induction")
    fixed = (FIX / "program.json").read_bytes()
    public = json.loads(fixed)["programs"][1][1]
    previous = json.loads((ROOT / "proofs/induction/program.json").read_text())["programs"][1][1]
    require(public == {**previous, "id": LAW, "decreases": None},
            "the new induction changed the public statement")
    require(run(HOST, profile, "substitution_law").encode() == fixed, "embedded Rust input changed")
    reference = jobs("substitution_law")
    for variant in ("full", "substitution_law", "recovered"):
        require((folder / f"{variant}.json").read_bytes() == fixed
                and jobs(variant) == reference, f"different elaboration of {variant}")
    helper, consumer = reference
    [job] = consumer["jobs"]
    require([step[1][0] for step in job["assigned"]["steps"]] ==
            ["fact", "specialize", "refl", "convert", "intro", "apply"]
            and job["assigned"]["steps"][0][1][1] == HELPER,
            "missing pointwise proof or helper")
    for branch in ("Add", "Mul"):
        calls = [j for j in helper["jobs"] if f"/{branch}/" in j["claim"]["name"]
                 and j["role"] == "pre0"]
        require(len(calls) == 2 and all(j["facts"] == ["variables"]
                and j["assigned"]["steps"] == [[0, ["hyp", 0]]] for j in calls),
                f"{branch} failed to pass the agreement hypothesis twice")
    requested, same = jobs("hole")
    require(same == consumer and requested["assembly"] == helper["assembly"]
            and requested["claim"] == helper["claim"], "local hole escaped to caller")
    old, new = helper["jobs"], requested["jobs"]
    require(len(old) == len(new) == 26 and old[0] == new[0] and old[2:] == new[2:],
            "the automation request affected more than one row")
    before, after = dict(old[1]["claim"]), dict(new[1]["claim"])
    require(after.pop("name") == before.pop("name") + "/hole0" and
            set(after.pop("allowed")) <= set(before.pop("allowed")) and after == before,
            "the local hole changed the judgment or increased its permissions")


def verify_replay(folder):
    ir = folder / "substitution_law.json"
    canonical = FIX / "proof.rs"
    text = closed_process("variables", ir, flags=FLAGS, whole=True, command="closed-source")
    require(text.encode() == canonical.read_bytes(), "changed canonical evidence")
    jobs = folder / "substitution_law.jobs.json"
    terms = folder / "named_proofs.json"
    terms.write_text(run(CHECK, "read-source", canonical))
    require(json.loads(run(QUOTE, "parse", jobs, canonical)) == json.loads(terms.read_text())
            and run(CHECK, "elaborate", terms).encode() == (FIX / "evidence.json").read_bytes(),
            "the evidence readers changed an explicit step")
    verified = closed_process("variables", ir, canonical, flags=FLAGS, whole=True)
    dependencies("substitution_law", verified["theorems"])
    closed_process("missing rule", ir, canonical, whole=True, flags=(*FLAGS, "--without", "Expr.subst_add"),
                   reject="rule Expr.subst_add is not allowed")
    closed_process("renamed binding", folder / "named.json", canonical, flags=FLAGS, whole=True,
                   reject="supplied text differs")
    closed_process("unfilled local request", folder / "hole.json", canonical, flags=FLAGS, whole=True,
                   reject="unfilled hole")
    print("same fixed assignments across three presentations and only one requested hole")


def verify_mutations(folder, profile):
    original = SOURCE.read_text()
    first = "eval_with(x, .., variables)"

    def edit(label, old, new, reject=None):
        require(old in original, old)
        path = folder / f"mut_{label}.rs"
        path.write_text(original.replace(old, new, 1))
        raw = run(ELAB, profile, path, reject=reject)
        if reject is None:
            ir = path.with_suffix(".json")
            ir.write_text(raw)
            return ir

    fixed = (FIX / "program.json").read_bytes()
    for index, args in enumerate([
        "x, s, .., variables", "x, s, env, .., variables",
        "x, .., mapped, variables", "x, .., env, mapped, variables",
        "x, s, .., mapped, variables", "infer(), .., variables",
    ]):
        result = edit(f"prefix_{index}", first, "eval_with(" + args + ")")
        require(result.read_bytes() == fixed, f"new expansion or new permissions for {args}")
    edit("shadow", "let left = subst(s, x);", "let env = mapped; let left = subst(s, x);",
         "duplicate binding env")
    edit("pattern", "Add(x, y) =>", "Add(x, env) =>", "duplicate binding env")
    edit("external", "eval_with(e, s, env, mapped, |i|", "eval_with(e, .., |i|",
         "only a recursive call can forward parameters")

    for label, args, reason in [
        ("smaller", ".., variables", "keep the decreasing argument outside .."),
        ("width", "x, .., env, mapped, s, variables", "forward only unchanged"),
        ("premise", "x, ..", "supply every proof"),
        ("twice", "x, .., .., variables", "use one forwarding range"),
        ("hidden", "x, .., secret", "unknown local evidence secret"),
        ("placement", "y, .., variables", "next change in this direction"),
        ("ambiguous", "x, s, variables", "ambiguous or missing arguments"),
    ]:
        edit(label, first, "eval_with(" + args + ")", reason)
    edit("escape", "|i| Eq::beta()", "variables", "unknown local evidence variables")

    def invalid(label, ir, reject):
        # Printing succeeds even for wrong evidence. Require a failed
        # kernel or proof check on the matching program and evidence.
        evidence = folder / f"bad_{label}.rs"
        evidence.write_text(closed_process(label, ir, flags=FLAGS, whole=True, command="closed-source"))
        closed_process(label, ir, evidence, flags=FLAGS, whole=True, reject=reject)

    invalid("index", edit("index", "variables(i);", "variables(0);"),
            "line1 / conclusion: target mismatch")
    invalid("environment", edit("env", "let mapped = |i: Nat| eval(s(i), env);",
                                "let mapped = |i: Nat| env(i);"), "conversion: propositions have different normal forms")
