"""Check where the environment used by substitution comes from."""
import json

from expressions import CHECK, ROOT, run
from lifting import normalized_plans
from witness import ELAB, direct, require

SOURCE = ROOT / "corpus/environment/beta.rs"
INSTALLED = ROOT / "proofs/induction/environment.json"
PREFIX = "let mapped = |i: Nat| eval(s(i), env);"
DEPS = {"Expr.induction", "Eq.trans", "proof.cut"} | {
    "Expr." + op + "_" + case for op in ("eval", "subst") for case in ("const", "var", "add", "mul")
}


def check(folder, profile):
    text = SOURCE.read_text()
    require((folder / "beta.json").read_bytes() == INSTALLED.read_bytes(), "stale installed proof")
    require(normalized_plans(folder / "repeat.json") == normalized_plans(folder / "once.json"),
            "moving mapped across the match changed a judgment, proof, permission or assembly")

    def lower(name, source, error=None):
        rust = folder / (name + ".rs")
        rust.write_text(source)
        ir = run(ELAB, profile, rust, reject=error)
        if error is None:
            program = rust.with_suffix(".json")
            program.write_text(ir)
            return program

    def subst(needle, after):
        require(text.count(needle) == 1, "stale environment edit " + needle)
        return text.replace(needle, after)

    expanded = lower("expanded", subst("Eq::beta()", "change(eval(s(i), env) == mapped(i), "
                                      "Eq::refl(eval(s(i), env)), 4096)"))
    require(expanded.read_bytes() == INSTALLED.read_bytes(),
            "the abbreviation changed evidence or the conversion budget")

    def bridge(name, holes, total):
        [plan] = json.loads((folder / (name + ".jobs.json")).read_text())["plans"]
        jobs = plan["jobs"]
        require(len(jobs) == total and sum("assigned" not in j for j in jobs) == holes,
                "unexpected number of roots or implicit search")
        if name in ("repeat", "once"):
            return
        [row] = [j for j in jobs if "/Var/" in j["claim"]["name"]
                 and j["claim"]["name"].endswith("/line1")]
        target = row["claim"]["target"]
        require(row["assigned"] == {
            "format": "alaya/certificate/1", "scopes": [], "conclusion": 1,
            "steps": [[0, ["refl", target[1][2]]], [0, ["convert", target, 0, 4096]]]},
            "expected exactly reflexivity of the left endpoint followed by conversion")
        return row["assigned"]

    bridge("once", 0, 17)
    bridge("repeat", 0, 17)
    require(bridge("beta", 0, 18) == bridge("focus", 5, 13),
            "automation elsewhere changed the variable argument")

    # A definition can mention both an earlier abbreviation and an argument.
    # A definition of the scrutinee sees its constructor in each arm.
    many = subst(PREFIX, "let old = env; let whole = e; let mapped = |i: Nat| eval(s(i), old);")
    many = many.replace("eval(e, mapped)", "eval(whole, mapped)")
    [info] = direct(lower("several", many))
    require(info["required"] == 18 and set(info["dependencies"]) == DEPS, "multiple lets changed the proof")

    for name, old, new, error in [
        ("later", PREFIX, "let mapped = |i: Nat| eval(s(i), old); let old = env;", "unknown value old"),
        ("captured", PREFIX, PREFIX + " let bad = x;", "unknown value x"),
        ("collision", "Var(i)", "Var(mapped)", "duplicate binding mapped"),
        ("shadow", PREFIX, PREFIX + " let env = mapped;", "duplicate binding env"),
        ("proof", PREFIX, PREFIX + " let h = Eq::refl(e);", "bind proof results inside"),
        ("untyped", PREFIX, PREFIX + " let h = Eq::beta();", "give this binding an expected equality"),
        ("assertion", PREFIX, PREFIX + " assert!(e == e);", "only mathematical lets"),
        ("hint", PREFIX, "#[using()] " + PREFIX, "solver annotations require an evidence binding"),
        ("scrutinee", "match e {", "let copy = e; match copy {", "match the declared decreasing parameter"),
    ]:
        lower(name, subst(old, new), error)
    lower("wrong_kind", """#[svr_proof::module] pub mod beta {
        pub fn take(p: Prop, hp: proof!(p)) -> proof!(p) { Eq::beta() }
    }""", "Eq::beta needs an expected equality")
    for name, old, new, error in [
        ("budget", "Eq::beta()", "Eq::beta(0)", "insufficient reduction budget"),
        ("endpoint", "== mapped(i)", "== env(i)", "different normal forms"),
        ("permission", "#[decreases(e)]", "#[decreases(e)] #[using()]", "Eq.trans outside enclosing proof"),
    ]:
        direct(lower(name, subst(old, new)), error)
    print("mapped elaborates once, all four arms preserve scope and the beta row is explicit")
