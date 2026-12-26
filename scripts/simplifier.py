"""Style controls for the universal law shared by the runtime examples."""
import json

from expressions import CHECK, ROOT, run
from witness import ELAB, HOST, direct, require

FLAGS = ("--profile", "simplify")
OLD = ROOT / "fixtures/m2"
SOURCE = ROOT / "crates/examples/src/simplify_law.rs"
CEILING = {
    "Expr.induction", "proof.cut", "Eq.trans", "Expr.eval_smartAdd",
    "Expr.simplify_const", "Expr.simplify_var", "Expr.simplify_add", "Expr.simplify_mul",
    "Expr.eval_const", "Expr.eval_var", "Expr.eval_add", "Expr.eval_mul",
}


def dependencies(style, proofs):
    law, = proofs
    required = {"simplification": 4, "named": 12, "all": 16, "simplify_law": 16, "leaves": 16}
    expected = CEILING
    if style == "simplification":
        expected = expected - {"Eq.trans"}
    elif style != "leaves":
        expected = expected - {"Expr.eval_const", "Expr.eval_var"}
    require(law["theorem"] == "simplification::eval_simplify" and law["exported"] and
            law["required"] == required[style] and set(law["dependencies"]) == expected,
            (style, "unexpected law, goals or rules", law))


def legacy(program, jobs, profile):
    """Only the exact historical source may request implicit search."""
    plan, = json.loads(jobs.read_text())["plans"]
    require(program.read_bytes() == (OLD / "law.program.json").read_bytes() and
            run(HOST, profile, "simplification") == program.read_text(), "wrong reference program")
    require(len(plan["jobs"]) == 4 and
            all(j["role"] == "post" and "assigned" not in j for j in plan["jobs"]),
            "legacy example must expose four solver obligations")
    direct(program, "unfilled hole", flags=FLAGS)
    evidence = run(ROOT / "target/debug/svr-solve", jobs)
    reference = OLD / "law.evidence.json"
    require(evidence == reference.read_text(), "narrower registry changed the reference proof")
    data = json.loads(run(CHECK, *FLAGS, "check", program, reference))
    require(data["ok"], "legacy comparison was not installed")
    dependencies("simplification", data["theorems"])
    print("simplifier legacy 4 implicit postconditions")


def check(folder, profile):
    def plan(name):
        [p] = json.loads((folder / (name + ".jobs.json")).read_text())["plans"]
        return p

    catalog = json.loads(profile.read_text())["catalog"]["rules"]
    require(len(catalog) == len(CEILING) and {r["id"] for r in catalog} == CEILING,
            "the independent rule set changed")
    law = folder / "simplify_law.json"
    require(run(HOST, profile, "simplify_law") == law.read_text(),
            "compiled and independently parsed programs differ")
    require((folder / "all.jobs.json").read_bytes() == (folder / "simplify_law.jobs.json").read_bytes(),
            "argument recovery changed a judgment, proof, permission or assembly")
    fixed = plan("simplify_law")
    for style in ("simplification", "all", "named", "simplify_law", "leaves"):
        p = plan(style)
        for key in fixed["claim"]:
            if key != "allowed":  # private paths in the assembly vary with the cuts
                require(p["claim"][key] == fixed["claim"][key], "different judgment")
        private = {"§/" + j["claim"]["name"].removesuffix("/hole0") for j in p["jobs"]}
        require(set(p["claim"]["allowed"]) <= CEILING | private, "extra assembly dependency")
        require(all(set(j["claim"]["allowed"]) <= CEILING for j in p["jobs"]),
                "a requirement exceeded the verifier's catalog")

    opened = plan("leaves")
    require(fixed["jobs"][2:] == opened["jobs"][2:] and fixed["claim"] == opened["claim"]
            and fixed["assembly"] == opened["assembly"], "search changed an induction step")
    for closed, gap in zip(fixed["jobs"][:2], opened["jobs"][:2]):
        a, b = closed["claim"], gap["claim"]
        require(gap["role"] == "hole" and b["name"] == a["name"] + "/hole0"
                and set(b["allowed"]) <= set(a["allowed"]) and
                all(a[k] == b[k] for k in a if k not in ("allowed", "name")),
                "the explicit leaf request changed the calculation")

    for rule, error in [("Expr.eval_smartAdd", "rule Expr.eval_smartAdd is not allowed"),
                        ("Expr.induction", "unknown or ambiguous data type Expr"),
                        ("Eq.trans", "missing composition rule for Eq")]:
        flags = (*FLAGS, "--without", rule)
        run(CHECK, *flags, "plan", law, reject=error)
        direct(law, error, flags)

    source = SOURCE.read_text()

    def mutate(name, old, new, error=None):
        require(old in source, "stale mutation " + name)
        path = folder / (name + ".rs")
        path.write_text(source.replace(old, new, 1))
        ir = run(ELAB, profile, path, reject=error)
        if error is None:
            program = path.with_suffix(".json")
            program.write_text(ir)
            return program

    mutate("constructor", "Expr::smartAdd(left, right)", "Expr::add(left, right)", "no matching change")
    mutate("base", "Expr::simplify_const()", "Expr::simplify_var()", "no matching change")
    mutate("wrong", "=> Expr::eval_smartAdd();", "=> Expr::eval_add();", "incompatible proposition shapes")
    mutate("swap", "eval_simplify(x, env), eval_simplify(y, env)",
           "eval_simplify(y, env), eval_simplify(x, env)", "equality does not explain")
    mutate("escape", "Eq::lift(Expr::simplify_var())", "eval_simplify(x, env)", "scope: unknown value x")
    row = "_ == eval(left, env) + eval(right, env)\n                        => Expr::eval_smartAdd();"
    mutate("skip", row, "", "equality does not explain")
    direct(mutate("deny", row, "#[using()] " + row), "rule Expr.eval_smartAdd is not allowed", FLAGS)
    direct(mutate("cycle", "let left =", "let bad = eval_simplify(e, env); let left ="),
           "requires a recursive field", FLAGS)
    print("same universal simplification law under twelve fixed rules")
