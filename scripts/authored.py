"""Refine the same judgment step by step. All replay invocations are fresh."""
import json

from expressions import CHECK, OUT, ROOT, QUOTE, check_roundtrip, run, write, coverage, main as replay_books

SOLVE = ROOT / "target/debug/svr-solve"
ELAB = ROOT / "target/debug/svr-elab"
HOST = ROOT / "target/debug/svr-examples"
SOURCE = ROOT / "crates/examples/src/evidence.rs"
TEXT = SOURCE.read_text()
CHAIN = TEXT.split("    #[theorem]\n    #[requires(h, p)]")[0] + "}\n"
EXACT = "exact!(Eq::trans(ab, bc));"
PROFILE = OUT / "profile.json"


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def book(label, source, reject=None):
    file = write(label + ".rs", source)
    data = run(ELAB, PROFILE, file, reject=reject)
    return None if reject else write(label + ".ir.json", data)


def plan(label, ir, reject=None):
    data = run(CHECK, "plan", ir, reject=reject)
    return None if reject else write(label + ".jobs.json", data)


def solve(label, jobs, *, closed=False, reject=None):
    args = ["--no-search"] if closed else []
    data = run(SOLVE, *args, jobs, reject=reject)
    return None if reject else write(label + ".evidence.json", data)


def check(ir, receipt, reject=None):
    data = run(CHECK, "check", ir, receipt, reject=reject)
    if not reject:
        require(json.loads(data)["ok"], "no independent result")


def direct(ir, reject=None):
    data = run(CHECK, "check", "--no-search", ir, reject=reject)
    if not reject:
        report = json.loads(data)
        require(report["ok"], "explicit book failed direct kernel replay")
        return report


def read(path):
    return json.loads(path.read_text())


def leaf(jobs):
    [[job]] = [p["jobs"] for p in read(jobs)["plans"]]
    return job


def run_versions():
    variants = {"declarative": "", "partial": "exact!(Eq::trans(ab, _));", "full": EXACT}
    cases = {}
    for label, body in variants.items():
        ir = book(label, CHAIN.replace(EXACT, body))
        jobs = plan(label, ir)
        proof = solve(label, jobs, closed=label == "full")
        check(ir, proof)
        cases[label] = (ir, jobs, proof)
    statements = [read(j)["plans"][0]["claim"] for _, j, _ in cases.values()]
    require(all(c == statements[0] for c in statements), "different root target or policy")
    _, automatic, auto_proof = cases["declarative"]
    _, partial, _ = cases["partial"]
    full_ir, full, fixed = cases["full"]
    a = leaf(automatic)["claim"]
    require(a == leaf(full)["claim"], "different open judgment")
    gap = leaf(partial)["claim"]
    require(gap["name"].endswith("/hole0") and gap["target"] == a["hypotheses"][0],
            "solver received something other than b == c")
    require(all(gap[k] == a[k] for k in ["vars", "hypotheses", "params", "allowed", "definitions"]),
            "a hole changed its environment")
    require("assigned" not in leaf(partial) and "assigned" in leaf(full), "bad solver split")
    # A separate Rust proof expression may answer exactly the residual
    # goal. Neither this file nor its parser can change the surrounding
    # inference. The original context contains bc at index zero.
    expr = """#[svr_proof::module]
    pub mod quoted { proof!("evidence::chain/post/hole0", h0); }"""
    good = write("hand.named.json", run(QUOTE, "parse", partial, write("hand.rs", expr)))
    require(json.loads(run(CHECK, "check-expressions", cases["partial"][0], good))["ok"],
            "the named residual proof did not close the author program")
    bad = write("bad.named.json", run(QUOTE, "parse", partial,
                                    write("bad.rs", expr.replace(", h0", ", h1"))))
    run(CHECK, "check-expressions", cases["partial"][0], bad, reject="hole0 / conclusion: target mismatch")
    auto_named = write("auto.named.json", run(CHECK, "quote", auto_proof))
    run(CHECK, "check-expressions", cases["partial"][0], auto_named, reject="coverage: unexpected")
    solve("fail", automatic, closed=True, reject="unfilled hole (search disabled)")
    solve("fail", partial, closed=True, reject="post/hole0: unfilled hole")
    direct(cases["declarative"][0], "post: unfilled hole (search disabled)")
    direct(cases["partial"][0], "post/hole0: unfilled hole (search disabled)")
    direct(full_ir)
    # Deliberately use an incomplete search policy. It cannot prove a = c
    # from the two assumptions, but the explicit chain still works.
    weaker = CHAIN.replace("#[using(ab, bc)]", "#[using(ab, bc)] #[by(assumption)]")
    weak = book("weak", weaker.replace(EXACT, ""))
    solve("weak", plan("weak", weak), reject="no local assumption matches")
    direct(book("explicit_weak", weaker))
    # The alternative really is a proof of this judgment. It cannot replace
    # the author-selected derivation, even though the target is unchanged.
    require(read(fixed) != read(auto_proof), "need distinct proofs for substitution control")
    check(full_ir, auto_proof, "supplied proof differs from authored expression")
    wrong = book("wrong", CHAIN.replace(EXACT, "exact!(Eq::trans(ab, ab));"))
    wrong_proof = solve("wrong", plan("wrong", wrong), closed=True)
    check(wrong, wrong_proof, "transitivity: endpoints differ")
    direct(wrong, "transitivity: endpoints differ")
    check(wrong, auto_proof, "supplied proof differs")
    check(full_ir, wrong_proof, "supplied proof differs")
    explicit = book("fixed_hole", CHAIN.replace(EXACT, "exact!(Eq::trans(ab, hole(a == b)));"))
    check(explicit, solve("fixed_hole", plan("fixed_hole", explicit)), "transitivity: endpoints differ")
    plan("hidden", book("hidden", CHAIN.replace("using(ab, bc)", "using(ab)")),
         "unavailable or ambiguous evidence bc")
    plan("denied", book("denied", CHAIN.replace(EXACT, "exact!(instantiate(Nat::le_refl, a));")),
         "permission: rule Nat.le_refl is not allowed")
    lost = book("missing", CHAIN.replace(EXACT, "exact!(Eq::trans(_, _));"))
    plan("missing", lost, "ambiguous hole")
    # A failed explicit assertion must fail even if the final proof is valid.
    bad_assert = book("assertion", CHAIN.replace(EXACT, "assert!(a == b, bc); " + EXACT))
    check(bad_assert, solve("assertion", plan("assertion", bad_assert), closed=True),
          "assert / conclusion: target mismatch")
    # The process with a deliberately unregistered strategy can only succeed
    # if it never invokes that strategy on a complete input.
    unused = book("unused", CHAIN.replace(EXACT, "#[by(no_such_solver)] " + EXACT))
    uj = plan("unused", unused)
    require(read(solve("unused", uj)) == read(fixed), "called solver on complete evidence")
    check(unused, fixed)
    dead = book("unused_hole", CHAIN.replace(EXACT,
                "exact!({ let unused = hole(a == b); Eq::trans(ab, bc) });"))
    direct(dead, "post/hole0: unfilled hole")
    print("same root and local policy, three levels of explicit evidence")


def scoped():
    unit = """#[svr_proof::module]
    pub mod scope {
        #[theorem]
        #[ensures(Forall(|x: Nat| Imp(x == a, x == a)))]
        pub fn under(a: Nat) {
            exact!(forall(|x: Nat| imply(x == a, |eq| _)));
        }
    }"""
    ir = book("under", unit)
    jobs = plan("under", ir)
    hole = leaf(jobs)
    require(hole["facts"] == ["eq"] and len(hole["claim"]["vars"]) == 2
            and hole["claim"]["hypotheses"] == [hole["claim"]["target"]],
            "missing binder in scoped hole")
    check(ir, solve("under", jobs))
    leak = book("leak", CHAIN.replace(EXACT,
                "exact!({ let inner = assume(a == c); within(inner, inner) });"))
    check(leak, solve("leak", plan("leak", leak), closed=True), "undischarged local context")
    book("escaped", CHAIN.replace(EXACT,
         "exact!({ let proof = imply(a == c, |inside| inside); inside });"), "unknown local evidence inside")
    plan("arity", book("arity", TEXT.replace("#[proof(ab, bc)]", "#[proof(ab)]")),
         "expects 2 precondition proofs")
    siblings = """#[svr_proof::module]
    pub mod scope {
        #[theorem]
        #[ensures(And(Forall(|i: Nat| i == i), Forall(|j: Nat| j == j)))]
        pub fn both() {
            exact!(And::intro(forall(|x: Nat| {let h = Eq::refl(x); h}),
                              forall(|x: Nat| {let h = Eq::refl(x); h})));
        }
    }"""
    direct(book("sibling", siblings))
    # These attributes are on inner expressions, not the designated
    # program point. A typo must never silently request automation.
    for old, replacement in [
        (EXACT, "exact!(Eq::trans(ab, #[proof(ab)] bc));"),
        (EXACT, "assert!(#[proof(bc)] a == b); " + EXACT),
        ("return start + 1;", "#[proof(ab)] start + 1"),
        ("let ac = Int::le_trans", "let ac = #[proof(bc, ab)] Int::le_trans"),
        ("match proof::or(p, q)", "match #[proof(choice)] proof::or(p, q)"),
        ("#[requires(h, p)]", "#[requires(#[proof(h)] h, p)]"),
    ]:
        require(old in TEXT, f"missing source anchor {old}")
        book("misplaced", TEXT.replace(old, replacement), "misplaced attribute")
    print("binder scope, mandatory assertions and per-premise coverage checked")


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    write(PROFILE.name, run(CHECK, "catalog"))
    ir = book("authored", TEXT)
    require(json.loads(run(HOST, PROFILE, "evidence")) == read(ir), "host did not stage the same proof")
    require(ir.read_bytes() == (ROOT / "proofs/authored/program.json").read_bytes(),
            "EvidenceBook is not using the staged author program")
    report = direct(ir)
    require(len(report["theorems"]) == 13 and sum(e["required"] for e in report["theorems"]) == 21,
            "direct replay omitted a theorem or an obligation")
    print("13 theorems checked from the author's program alone")
    jobs = plan("authored", ir)
    leaves = [j for p in read(jobs)["plans"] for j in p["jobs"]]
    require(len(leaves) == 21 and all("assigned" in j for j in leaves), "expected 21 explicit proofs")
    proof = solve("authored", jobs, closed=True)
    check_roundtrip("authored", [], ir, proof)
    run_versions()
    scoped()


if __name__ == "__main__":
    replay_books()
    main()
    coverage()
