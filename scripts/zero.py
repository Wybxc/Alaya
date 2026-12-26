"""Keep a constructor test distinct from the arithmetic equation it implies."""
import json

from expressions import CHECK, ROOT, run
from witness import ELAB, HOST, direct, require

FLAGS = ("--profile", "zero")
SOURCE = ROOT / "crates/examples/src/smart_add.rs"
FIXED = ROOT / "proofs/smart_add"
RULES = {
    "Expr.drop_zero", "Expr.keep_add", "Int.add_zero", "Expr.eval_const", "Expr.eval_add",
    "proof.if", "proof.cut", "Eq.trans",
}


def dependencies(style, proofs):
    proof, = proofs
    count = {"direct": 9, "facts": 13, "smart_add": 11, "lemma": 11, "leaf": 11}
    require(proof["theorem"] == "addition::value_sum" and proof["exported"] and
            proof["required"] == count[style] and set(proof["dependencies"]) == RULES,
            (style, "lost a case, equation or piece of reasoning", proof))


def check(folder, profile):
    def plan(style):
        [p] = json.loads((folder / (style + ".jobs.json")).read_text())["plans"]
        return p

    catalog = json.loads(profile.read_text())["catalog"]["rules"]
    require(len(catalog) == 9 and {r["id"] for r in catalog} == RULES | {"Expr.induction"},
            "unexpected external helper or missing constructor registration")
    selected = folder / "smart_add.json"
    require(selected.read_bytes() == (FIXED / "program.json").read_bytes()
            and run(HOST, profile, "smart_add") == selected.read_text(),
            "one of the two Rust inputs changed")
    source = run(CHECK, *FLAGS, "closed-source", selected)
    require(source == (FIXED / "proof.rs").read_text() ==
            run(CHECK, "source", FIXED / "evidence.json"), "stale helper proof")

    whole, opened = plan("smart_add"), plan("leaf")
    step, gap = whole["jobs"][1], opened["jobs"][1]
    require(gap["role"] == "hole" and gap["facts"] == step["facts"] == ["literal"] and
            set(gap["claim"]["allowed"]) <= set(step["claim"]["allowed"]) and
            all(gap["claim"][k] == step["claim"][k] for k in step["claim"]
                if k not in ("name", "allowed")), "wrong leaf goal")
    opened["jobs"][1] = step
    require(whole == opened, "the single search request affected another root or assembly")
    arms = whole["jobs"]
    require(all("literal" in j["facts"] and "other" not in j["facts"] for j in arms[:8])
            and all("other" in j["facts"] and {"literal", "vanished"}.isdisjoint(j["facts"])
                    for j in arms[8:]), "decision or local fact out of scope")

    for rule in ("Expr.drop_zero", "Expr.keep_add", "Int.add_zero", "proof.if"):
        error = "unregistered principle proof.if" if rule == "proof.if" else f"rule {rule} is not allowed"
        flags = (*FLAGS, "--without", rule)
        run(CHECK, *flags, "plan", selected, reject=error)
        direct(selected, error, flags)

    def change(name, s, error=None):
        f = folder / (name + ".rs")
        f.write_text(s)
        ir = run(ELAB, profile, f, reject=error)
        if error is None:
            program = f.with_suffix(".json")
            program.write_text(ir)
            return program

    text = SOURCE.read_text()
    for label, old, new, error in [
        ("semantic", "right == Const(0)", "eval(right, env) == 0", "equality does not explain"),
        ("cross", "Expr::keep_add(other)", "Expr::keep_add(literal)", "unknown local evidence literal"),
        ("local", "Expr::keep_add(other)", "Expr::keep_add(vanished)", "unknown local evidence vanished"),
        ("swapped", "Eq::lift(literal)", "Eq::lift(other)", "unknown local evidence other"),
        ("direction", "Eq::symm(vanished)", "vanished", "equality does not explain"),
    ]:
        require(old in text, "stale mutation " + label)
        change(label, text.replace(old, new, 1), error)
    change("missing", text[:text.index("        } else {")] + "        }\n    }\n}",
           "if expression needs both branches")
    direct(change("mask", text.replace("_ == 0 =>", "#[using()] _ == 0 =>")),
           "rule Expr.eval_const is not allowed", FLAGS)
    direct(change("unused", text.replace("let vanished:",
                  "assert!(left == left, Eq::refl(right)); let vanished:")), "target mismatch", FLAGS)
    inline = (ROOT / "corpus/zero/direct.rs").read_text()
    change("ambiguous", inline.replace("Eq::lift(Expr::eval_const())", "Eq::lift(auto())"),
           "ambiguous change in Eq::lift")
    qualified = change("qualified", text.replace("Const(0)", "Expr::Const(0)")
                       .replace("eval(Add(left, right)", "eval(Expr::Add(left, right)"))
    require(qualified.read_bytes() == selected.read_bytes(),
            "qualifying a constructor changed proof IR")
    # Independent polymorphic family. Qualifiers may shift source columns.
    # Compare proof plans modulo those sites, then replay the new script.
    from lifting import without_sites
    standard = folder / "standard.json"
    standard.write_text(run(CHECK, "catalog"))
    before = (ROOT / "corpus/append_assoc/complete.rs").read_text()
    after = (before.replace("Nil =>", "List::Nil =>")
             .replace("Cons(x, tail) =>", "List::Cons(x, tail) =>").replace("cons(x,", "Cons(x,"))
    require(before != after and "List::Cons" in after, "stale constructor test")

    def lists(label, s, reject=None):
        path = folder / (label + ".rs")
        path.write_text(s)
        ir = run(ELAB, standard, path, reject=reject)
        if reject is None:
            program = path.with_suffix(".json")
            program.write_text(ir)
            return program

    old = lists("original", before)
    new = lists("qualified_list", after)
    require(without_sites(run(CHECK, "plan", old)) == without_sites(run(CHECK, "plan", new)),
            "constructor spelling affected a polymorphic judgment")
    direct(new)
    lists("wrong_family", after.replace("List::Nil", "Expr::Nil"), "qualifier differs")
    print("zero test and semantic equality remain separate under a fixed nine-rule profile")
