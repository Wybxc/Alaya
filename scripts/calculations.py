"""Proof application is deterministic. Only an explicit hole requests search."""
import json

from expressions import CHECK, ROOT, run
from witness import ELAB, HOST, direct, require
from styles import rustc
import placement

OUT = ROOT / "out/calculations"
PROFILE = OUT / "profile.json"
SOURCE = ROOT / "crates/examples/src/calculations.rs"
TEXT = SOURCE.read_text()
FROZEN = ROOT / "proofs/calculations/program.json"
CHAIN = "Int::le_trans(Int::le_trans(ab, bc), cd)"
WRITTEN = TEXT[TEXT.index("calc!"):TEXT.index("\n    }\n\n    pub fn through")]
SINGLE = TEXT[:TEXT.index("    pub fn through")].rstrip().replace(WRITTEN, CHAIN) + "\n}\n"
SOLVE = ROOT / "target/debug/svr-solve"


def save(name, value):
    path = OUT / name
    path.write_text(value)
    return path


def lower(name, text, reject=None):
    raw = run(ELAB, PROFILE, save(name + ".rs", text), reject=reject)
    if reject is None:
        return save(name + ".json", raw)


def plan(program):
    return json.loads(run(CHECK, "plan", program))["plans"]


def variant(name, expr, reject=None):
    return lower(name, SINGLE.replace(CHAIN, expr), reject)


def recovery():
    original = variant("compact", CHAIN)
    first = plan(original)[0]
    full = "Int::le_trans(a, c, d, Int::le_trans(a, b, c, ab, bc), cd)"
    partial = "Int::le_trans(infer(), c, d, Int::le_trans(a, infer(), c, ab, bc), cd)"
    for name, expression in [("full", full), ("partial", partial)]:
        explicit = variant(name, expression)
        require(explicit.read_bytes() == original.read_bytes() and plan(explicit)[0] == first,
                "recovery changed the actual derivation")
        direct(explicit)
    direct(variant("named", "let ac = Int::le_trans(ab, bc); Int::le_trans(ac, cd)"))
    applied = TEXT.replace("step(hx)", "step(x, hx)").replace(
        "through(hx, first)", "through::<A>(r, s, x, hx, first)").replace(
        "through(hs, second)", "through::<A>(s, t, x, hs, second)")
    require(lower("full_types", applied).read_bytes() == FROZEN.read_bytes(),
            "implicit types, higher-order inputs or local function applied differently")
    variant("conflict", "Int::le_trans(ab, cd)", "conflicting mathematical parameter")
    variant("ambiguous", "Int::le_trans(auto(), auto())", "unresolved mathematical parameter 2")
    variant("layout", "Int::le_trans(a, b, ab, cd)", "ambiguous or missing arguments")
    variant("value_hole", "Int::le_trans(a, _, d, ab, cd)", "mathematical parameter uses infer()")
    variant("proof_slot", "Int::le_trans(a, b, d, ab, infer())", "cannot supply evidence")
    wrong = "Int::le_trans(a, b, d, ab, cd)"
    direct(variant("wrong_explicit", wrong), "application: wrong premise")
    scope = """#[svr_proof::module] pub mod scope {
        pub fn escape<A>(x: A, refl: fn(t: A) -> Proof<{ t == t }>,
            take: fn(a: A, h: fn(b: A) -> Proof<{ a == b }>) -> Proof<{ x == x }>)
                -> Proof<{ x == x }> { take(refl) }
    }"""
    lower("escape", scope, "would capture a local binder")
    # A chosen premise fixes the middle. The expected conclusion fixes
    # the other endpoint. The missing proof remains a separate request.
    partial = variant("one_hole", "Int::le_trans(ab, auto())")
    direct(partial, "unfilled hole")
    jobs = plan(partial)[0]["jobs"]
    require(len(jobs) == 1 and jobs[0]["role"] == "hole", "missing proof obligation")
    require(jobs[0]["claim"]["target"] == ["app", ["app", ["const", "Int.le", []],
             ["var", 2]], ["var", 0]], "wrong expected conclusion for hole")
    print("full, recovered and annotated mathematical slots agree")


def calculations():
    two = "calc! { a <= b => ab; b <= c => bc; }"
    ref = variant("inline", WRITTEN)
    jobs = plan(ref)[0]["jobs"]
    require([j["role"] for j in jobs] == ["line0", "line1", "line2", "post"]
            and [j["claim"]["target"] for j in jobs[:3]] ==
            list(reversed(jobs[0]["claim"]["hypotheses"])), "discarded a calculation row")
    raw = json.loads(ref.read_text())
    for name, proof in [
        ("argument", "Int::le_trans(" + two + ", cd)"),
        ("let_calc", "let ac = " + two + "; Int::le_trans(ac, cd)"),
        ("row_block", WRITTEN.replace("=> bc", "=> { let local = bc; local }")),
        ("nested", "Int::le_trans({ if a <= b { " + two +
         " } else { Int::le_trans(ab, bc) } }, cd)"),
        ("lemma", "fn bridge() -> Proof<{ a <= c }> { " + two +
         " } Int::le_trans(bridge(), cd)"),
    ]:
        p = variant(name, proof)
        require(json.loads(p.read_text())["programs"][0][1] == raw["programs"][0][1],
                "changed the signature during local replacement")
        outer = plan(p)[0]["jobs"][-1]
        require(outer["claim"]["allowed"] == jobs[-1]["claim"]["allowed"]
                and outer["claim"]["target"] == jobs[-1]["claim"]["target"],
                "changed target or authority")
        direct(p)
    # The author names a hole. The solver receives only that row.
    open_row = variant("row_hole", WRITTEN.replace("=> bc", "=> auto()"))
    direct(open_row, "unfilled hole")
    todo = save("edge-jobs.json", run(CHECK, "plan", open_row))
    roots = json.loads(todo.read_text())["plans"][0]["jobs"]
    require([j["role"] for j in roots] == ["line0", "hole", "line2", "post"]
            and roots[1]["claim"]["target"] == jobs[1]["claim"]["target"],
            "a solver was asked to replace the chain")
    reply = save("responses.json", run(SOLVE, todo))
    require(json.loads(run(CHECK, "check", open_row, reply))["ok"], "edge proof rejected")
    bad = json.loads(reply.read_text())
    del bad["answers"][1]
    run(CHECK, "check", open_row, save("removed.json", json.dumps(bad)), reject="coverage: missing")
    for name, expr, reason in [
        ("skip", WRITTEN.replace("b <= c => bc;", ""), "gap at line 1"),
        ("end", WRITTEN.replace("c <= d => cd;", ""), "wrong final endpoint"),
        ("swap", WRITTEN.replace("=> bc", "=> cd"), "target mismatch"),
        ("unused", WRITTEN.replace("=> bc", "=> { assert!(a <= b, cd); bc }"), "target mismatch"),
        ("hidden_row", WRITTEN.replace("b <= c", "#[using(cd)] b <= c"), "unavailable or ambiguous"),
    ]:
        direct(variant(name, expr), reason)
    direct(lower("no_join", SINGLE.replace("pub fn chain", "#[using(ab, bc, cd)] pub fn chain")
                 .replace(CHAIN, WRITTEN)), "permission: Int.le_trans outside enclosing proof")
    variant("implicit", WRITTEN.replace(" => ab", ""), "each calculation edge needs")
    variant("empty", "calc! {}", "empty calculation")
    variant("leaked", WRITTEN.replace("=> ab", "=> { let x = ab; x }").replace("=> bc", "=> x"),
            "unknown local evidence x")
    variant("assertion", WRITTEN.replace("=> ab", "=> { assert!(a <= b); ab }"),
            "assertion requires evidence")
    under = """#[svr_proof::module] pub mod under {
        pub fn binder(p: Prop) -> Proof<{ Forall(|x: Int| x <= x) }> {
            forall(|x: Int| calc! { x <= x => Int::le_refl(x); x <= x => Int::le_refl(x); })
        }
    }"""
    direct(lower("under", under))
    for kind, substitute, rule in [("equality", "==", "Eq.trans"), ("nat", "<=", "Nat.le_trans")]:
        text = SINGLE.replace(CHAIN, WRITTEN).replace("<=", substitute).replace("Int", "Nat")
        require(rule in direct(lower(kind, text))[0]["dependencies"], "hard-coded relation")
    print("ordered calculations replayed in arguments, lets, blocks, branches, lemmas and binders")


def mixed():
    text = (ROOT / "corpus/two_steps/rows.rs").read_text()
    strict = lower("strict", text)
    frozen = ROOT / "proofs/calculations/strict.json"
    require(strict.read_bytes() == frozen.read_bytes(), "stale mixed expression")
    jobs = plan(strict)[0]["jobs"]
    require([j["role"] for j in jobs] ==
            ["return", "package", "package", "line0", "line1", "assert", "return"],
            "the two witness calls and row obligations must all remain")
    left, right, bound, result = [j["claim"]["target"] for j in jobs[-4:]]
    require(left[1][1] == ["const", "Int.le", []] and right[1][1] == ["const", "Int.lt", []]
            and left[2] == right[1][2] and bound == result ==
            ["app", ["app", right[1][1], left[1][2]], right[2]], "wrong mixed relation")
    rule = "Int.lt_of_le_of_lt"
    require(rule in direct(strict)[0]["dependencies"], "mixed rule absent")
    direct(strict, "missing composition rule", flags=("--without", rule))
    narrowed = text.replace("let bound =", "#[using(ha,hb,Int::next_le_of_lt)] let bound =")
    direct(lower("deny_join", narrowed), "permission: Int.lt_of_le_of_lt outside enclosing proof")
    direct(lower("wrong_edge", text.replace("=> hb;", "=> ha;")), "target mismatch")
    direct(lower("gap", text.replace("_ < b", "n < b")), "gap at line 1")
    direct(lower("missing_edge", text.replace("_ < b => hb;", "")), "target mismatch")

    # Left-associated accumulation must update the resulting relation,
    # without inferring a witness or asking a solver to choose a join.
    long = SINGLE.replace("cd: Proof<{ c <= d }>", "cd: Proof<{ c < d }>").replace(
        "Proof<{ a <= d }>", "Proof<{ a < d }>").replace(CHAIN, WRITTEN.replace("c <= d", "_ < d"))
    combined = lower("long", long)
    require({"Int.le_trans", rule} <= set(direct(combined)[0]["dependencies"]),
            "lost a join on the longer path")
    lower("unsupported", long.replace("a <= b", "a < b"), "no registered composition")
    # An injected frontend table cannot install a join, change its output
    # relation or disambiguate duplicate registrations.
    table = json.loads(PROFILE.read_text())
    entry = ["Int.le", "Int.lt", "Int.lt"]
    require(table["composition"].count(entry) == 1, "wrong profile")
    path = save("rows.rs", text)
    table["composition"].append(entry)
    run(ELAB, save("duplicate-catalog.json", json.dumps(table)), path,
        reject="ambiguous composition")
    table["composition"].pop()
    table["composition"][table["composition"].index(entry)] = ["Int.le", "Int.lt", "Int.le"]
    forged = run(ELAB, save("wrong-catalog.json", json.dumps(table)), path)
    run(CHECK, "plan", save("forged.json", forged), reject="expected Int.le, got Int.lt")
    print("ordered mixed rules and their restrictions checked independently")


def endpoints():
    # The last premise proves the outer goal immediately. It must never
    # rescue a wrong row, missing reason, gap, or disallowed direct proof.
    text = """#[svr_proof::module] pub mod endpoints {
        #[using(ax, xy, yd, shortcut)]
        pub fn move_bound(a: Int, x: Int, y: Int, d: Int,
            ax: proof!(a == x), xy: proof!(x < y), yd: proof!(y == d),
            shortcut: proof!(a < d)) -> proof!(a < d) {
            calc! {
                a == x => ax;
                _ < y => xy;
                _ == d => yd;
            }
        }
    }"""
    program = lower("both_sides", text)
    flags = ("--without", "Eq.trans")
    [report] = direct(program, flags=flags)
    require(report["dependencies"] == ["proof.cut"], "unexpected transport lemma")
    [tree] = plan(program)
    instructions = [step[1][0] for step in tree["assembly"]["steps"]]
    require(instructions.count("transport") == 2 and instructions.count("congr") == 3
            and instructions.count("symm") == 1, "different orientation or dropped endpoint")
    require([j["role"] for j in tree["jobs"]] == ["line0", "line1", "line2", "post"]
            and all(j["claim"]["allowed"] == [] for j in tree["jobs"]), "changed edge permission")
    for name, old, new, reason in [
        ("left_reversed", "=> ax;", "=> Eq::symm(ax);", "target mismatch"),
        ("right_reversed", "=> yd;", "=> Eq::symm(yd);", "target mismatch"),
        ("middle_shortcut", "=> xy;", "=> shortcut;", "target mismatch"),
        ("missing_first", "a == x => ax;", "x == x => Eq::refl(x);", "gap at line 0"),
        ("gap", "_ < y", "a < y", "gap at line 1"),
        ("hidden_fact", "ax, xy, yd, shortcut", "ax, yd, shortcut", "ambiguous evidence xy"),
        ("middle_hole", "=> xy;", "=> auto();", "unfilled hole"),
    ]:
        direct(lower("endpoints_" + name, text.replace(old, new)), reason)
    # Composition with a different binary predicate, with neither a
    # comparison registration nor a transitivity principle for Or.
    source = text.replace("Int", "Prop").replace("x < y", "Or(x, y)").replace(
        "a < d", "Or(a, d)").replace("_ < y", "Or(x, y)").replace("_ == d", "y == d")
    direct(lower("propositions", source), flags=flags)
    duplicate = json.loads(PROFILE.read_text())
    duplicate["composition"].append(["Eq", "Int.lt", "Int.lt"])
    run(ELAB, save("ambiguous-transport.json", json.dumps(duplicate)),
        save("ambiguous-transport.rs", text), reject="ambiguous composition with equality")
    # Two consecutive equalities still need the authorized Eq join.
    doubled = text.replace("x: Int,", "b: Int, x: Int,").replace(
        "ax: proof!(a == x)", "ab: proof!(a == b), bx: proof!(b == x)").replace(
        "a == x => ax;", "a == b => ab; _ == x => bx;").replace("ax, xy", "ab, bx, xy")
    direct(lower("hidden_transitivity", doubled), "permission: Eq.trans outside")
    named = lower("explicit_transitivity", doubled.replace("ab, bx, xy", "ab, bx, xy, Eq::trans"))
    direct(named)
    direct(named, "unknown or ambiguous Eq.trans", flags=flags)
    print("equality transports both endpoints, preserving oriented proofs and permissions")


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    save("profile.json", run(CHECK, "catalog"))
    program = lower("calculations", TEXT)
    require(run(HOST, PROFILE, "calculations") == FROZEN.read_text() == program.read_text(),
            "the two Rust staging paths disagree with the installed program")
    results = direct(program)
    require(results[0]["dependencies"] == ["Int.le_trans", "proof.cut"] and not results[1]["dependencies"]
            and results[2]["dependencies"] == ["calculations::through", "proof.cut"],
            "unexpected direct references")
    recovery()
    placement.check(OUT, PROFILE, rustc)
    calculations()
    mixed()
    endpoints()


if __name__ == "__main__":
    main()
