"""A using list is a lexical upper bound, including for explicit holes."""
import json

from expressions import CHECK, ROOT, run
from witness import ELAB, direct, require

OUT = ROOT / "out/policies"
PROFILE = OUT / "profile.json"


def save(name, data):
    path = OUT / name
    path.write_text(data)
    return path


def lower(name, source, reject=None):
    data = run(ELAB, PROFILE, save(name + ".rs", source), reject=reject)
    if not reject:
        return save(name + ".json", data)


def block(body, mask="hp", result="p"):
    return f"""#[svr_proof::module]
    pub mod limits {{
        #[using({mask})]
        pub fn take(p: Prop, q: Prop, hp: proof!(p), hq: proof!(q)) -> proof!({result}) {{
            {body}
        }}
    }}
    """


def jobs(program):
    [plan] = json.loads(run(CHECK, "plan", program))["plans"]
    return plan["jobs"]


def locals_and_binders():
    good = lower("fresh", block("let fresh = hp; fresh"))
    direct(good)
    steps = jobs(good)
    require([j["facts"] for j in steps] == [["hp"], ["fresh", "hp"]]
            and all(not j["claim"]["allowed"] for j in steps), "lexical context mismatch")
    for name, body in [
        ("narrow", "let fresh = hp; #[using(fresh)] return fresh;"),
        ("capture", "fn here() -> proof!(p) { hp } here()"),
        ("local", "fn id(h: proof!(p)) -> proof!(p) { h } id(hp)"),
        ("branches", "#[given(yes, no)] if p { yes } else { hp }"),
        ("inside", "#[using(hp)] return { let fresh = hp; fresh };"),
    ]:
        direct(lower(name, block(body)))
    for name, body, reject in [
        ("override", "#[using(hq)] return hq;", "permission: hq outside"),
        ("captured", "fn here() -> proof!(q) { hq } here()", "unavailable or ambiguous evidence hq"),
        ("nested", "#[using(hp)] return { #[using(hq)] return hq; };", "permission: hq outside"),
        ("widen", "#[using(hq)] fn here() -> proof!(q) { hq } here()", "permission: hq outside"),
        ("unused", "let x = hq; hq", "unavailable or ambiguous evidence hq"),
    ]:
        direct(lower(name, block(body, result="q")), reject)
    # This time the signature permits both, only the inner return restricts.
    direct(lower("inner", block("#[using(hp)] return { #[using(hq)] return hq; };",
                                "hp,hq", "q")), "permission: hq outside")
    direct(lower("empty", block("hp", "")), "unavailable or ambiguous evidence hp")
    direct(lower("duplicate", block("hp", "hp,hp")), "using: duplicate entry")
    # Bypass syn, change a real IR node and present the nested policy to Lean.
    bad = json.loads(good.read_text())
    site, _, body = bad["programs"][0][2]["restrict"]
    bad["programs"][0][2]["restrict"][2] = {"restrict": [site, ["hq"], body]}
    direct(save("forged.json", json.dumps(bad)), "permission: hq outside")
    lower("reflection", block("#[using(hq)] by_contract!(premise(0));"),
          "by_contract already has a declaration policy")


def scoped_work():
    package = (ROOT / "corpus/map/roles.rs").read_text()
    masked = package.replace("pub fn map", "#[using(found, step)] pub fn map")
    result = lower("package", masked)
    direct(result)
    require([j["facts"] for j in jobs(result)] == [
        ["step", "found"], ["ha", "step", "found"], ["hs", "ha", "step", "found"]],
        "package binder invisible")
    direct(lower("no_step", masked.replace("using(found, step)", "using(found)")),
           "unavailable or ambiguous evidence step")
    structural = """#[svr_proof::module] pub mod structural {
        #[decreases(xs)]
        #[using()]
        pub fn same<A>(xs: List<A>) -> proof!(xs == xs) {
            match xs {
                Nil => Eq::refl(xs),
                Cons(x, tail) => { let ih = same(tail); Eq::refl(xs) }
            }
        }
    }"""
    recursive = lower("induction", structural)
    direct(recursive)
    require([j["facts"] for j in jobs(recursive)] == [[], ["ih"]],
            "a fresh induction result was lost")
    direct(lower("too_large", structural.replace("same(tail)", "same(xs)")), "decreases:")


def palette():
    code = """#[svr_proof::module] pub mod ceiling {
        #[using(Int::lt_add_one)]
        pub fn next(n: Int, p: Prop) -> proof!(n < n + 1) {
            Int::lt_add_one(n)
        }
    }"""
    program = lower("rule", code)
    direct(program)
    direct(program, "Int.lt_add_one", flags=("--without", "Int.lt_add_one"))
    direct(lower("removed", code.replace("using(Int::lt_add_one)", "using()")),
           "permission: rule Int.lt_add_one is not allowed")
    for key, scope in [("named", ["Int.lt_add_one"]), ("empty", [])]:
        body = code.replace("Int::lt_add_one(n)", "auto()")
        if not scope:
            body = body.replace("using(Int::lt_add_one)", "using()")
        hole = lower("hole_" + key, body)
        direct(hole, "unfilled hole")
        [job] = jobs(hole)
        require(job["claim"]["allowed"] == scope, "unexpected hole palette")
    narrowed = lower("inner_hole", block("let x = hp; #[using(x)] return auto();"))
    [_, final] = jobs(narrowed)
    require(final["facts"] == ["x"] and not final["claim"]["allowed"],
            "hole recovered a hidden premise")


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    save("profile.json", run(CHECK, "catalog"))
    locals_and_binders()
    scoped_work()
    palette()
    print("Lexical permissions checked across signatures, binders, fresh facts and holes")


if __name__ == "__main__":
    main()
