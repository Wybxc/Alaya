"""Proof application is deterministic. Only an explicit hole requests search."""
import json

from expressions import CHECK, ROOT, run
from witness import ELAB, HOST, direct, require

OUT = ROOT / "out/calculations"
PROFILE = OUT / "profile.json"
SOURCE = ROOT / "crates/examples/src/calculations.rs"
TEXT = SOURCE.read_text()
FROZEN = ROOT / "proofs/calculations/program.json"
CHAIN = "Int::le_trans(Int::le_trans(ab, bc), cd)"
SINGLE = TEXT[:TEXT.index("    pub fn through")].rstrip() + "\n}\n"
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


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    save("profile.json", run(CHECK, "catalog"))
    program = lower("calculations", TEXT)
    require(run(HOST, PROFILE, "calculations") == FROZEN.read_text() == program.read_text(),
            "the two Rust staging paths disagree with the installed program")
    results = direct(program)
    require(results[0]["dependencies"] == ["Int.le_trans"] and not results[1]["dependencies"]
            and results[2]["dependencies"] == ["calculations::through", "proof.cut"],
            "unexpected direct references")
    recovery()


if __name__ == "__main__":
    main()
