"""Small counterexamples at the boundary where each error must be rejected."""
import json
from pathlib import Path
import tempfile

from replay import CHECK, ELAB, QUOTE, ROOT, SOLVE, require, run

# A proof of existence is neither an A nor permission to export a local A.
LOWERING = [
    ("""pub fn f<A>(r: fn(A) -> Prop, h: exists!(x: A, r(x))) -> exists!(x: A, r(x)) {
            (h, h)
        }""", "unknown value h"),
    ("""pub fn f<A>(r: fn(A) -> Prop, h: exists!(x: A, r(x))) -> exists!(x: A, r(x)) {
            let copy: exists!(x: A, r(x)) = { let (m, hm) = h; (m, hm) };
            (m, hm)
        }""", "unknown value m"),
    ("""pub fn f(p: Prop, h: proof!(p)) -> proof!(p) {
            #[given(hp, hn)] if p { hp } else { hp }
        }""", "unknown local evidence hp"),
    ("""pub fn f(p: Prop, h: proof!(p)) -> proof!(p) {
            assert!(p, h); by_contract!(h);
        }""", "by_contract! must be the entire"),
    ("""#[decreases(xs)]
        pub fn f<A>(xs: List<A>) -> proof!(xs == xs) {
            match xs { Nil => Eq::refl(xs), Cons(_, tail) => f(..) }
        }""", "decreasing argument"),
]

PLANNING = [
    ("#[using()] pub fn f(p: Prop, h: proof!(p)) -> proof!(p) { h }", "unavailable"),
    ("""#[using(ab, bc)]
        pub fn f(a: Int, b: Int, c: Int, ab: proof!(a <= b), bc: proof!(b <= c))
             -> proof!(And(a <= c, b <= c)) { (ab.trans(bc), bc) }""", "Int.le_trans is not allowed"),
    ("""#[decreases(xs)]
        pub fn f<A>(xs: List<A>) -> proof!(xs == xs) {
            match xs {
                Nil => Eq::refl(xs),
                Cons(_, tail) => { let ih = f(xs); Eq::refl(xs) }
            }
        }""", "decreases:"),
]

# These all elaborate and plan. A true final theorem cannot excuse a false
# intermediate assertion, an invalid branch or mismatched endpoints.
REVIEW = [
    ("""pub fn f(p: Prop, q: Prop, h: proof!(p)) -> proof!(p) {
            assert!(q, h); h
        }""", "assert / conclusion: target mismatch"),
    ("""pub fn f(p: Prop, q: Prop, h: proof!(p), wrong: proof!(q)) -> proof!(p) {
            if p { h } else { wrong }
        }""", "case1/post / conclusion: target mismatch"),
    ("""pub fn f<A>(a: A, b: A, c: A, d: A, ab: proof!(a == b), cd: proof!(c == d))
             -> proof!(a == d) { ab.trans(cd) }""", "endpoints differ"),
    ("""pub fn f(p: Prop, q: Prop, h: proof!(Or(p, q))) -> proof!(p) {
            match proof::or(h) { Left(hp) => hp, Right(hq) => hq }
        }""", "Right/post / conclusion: target mismatch"),
]


def check(folder):
    def write(name, data):
        p = folder / name
        p.write_text(data if isinstance(data, str) else json.dumps(data))
        return p

    profile = write("profile.json", run(CHECK, "catalog"))

    def lower(body, reject=None):
        source = write("control.rs", "#[alaya::module] pub mod controls {\n" + body + "\n}")
        data = run(ELAB, profile, source, reject=reject)
        if reject is None:
            return write("book.json", data)

    for body, error in LOWERING:
        lower(body, error)
    for body, error in PLANNING:
        run(CHECK, "plan", lower(body), reject=error)
    for body, error in REVIEW:
        run(CHECK, "check", "--no-search", lower(body), reject=error)

    ir = lower("""pub fn f(p: Prop, h: proof!(p)) -> proof!(p) {
        assert!(p, h);
        auto()
    }""")
    run(CHECK, "check", "--no-search", ir, reject="unfilled hole")
    # The definition file is untrusted even when supplied without Rust.
    # A declaration can refer only to previously checked declarations.
    ident = {"id": "identity", "params": 0, "args": [["prop"]], "result": ["prop"],
             "body": ["var", 0], "transparency": "transparent"}
    recursive = dict(ident, body=["app", ["const", "identity", []], ["var", 0]])
    run(CHECK, "--definitions", write("defs.json", [ident]), "plan", ir)
    for invalid in ([ident, ident], [recursive], [dict(ident, id="And")]):
        run(CHECK, "--definitions", write("defs.json", invalid), "plan", ir,
            reject="invalid mathematical definitions:")
    jobs = write("jobs.json", run(CHECK, "plan", ir))
    answers = write("answers.json", run(SOLVE, jobs))
    quoted = write("named.json", run(CHECK, "quote", answers))
    named = write("evidence.rs", run(QUOTE, "print", jobs, quoted))
    canonical = write("canonical.rs", run(CHECK, "source", answers))
    require(json.loads(run(QUOTE, "parse", jobs, named)) == json.loads(run(CHECK, "read-source", canonical))
            == json.loads(quoted.read_text()), "Rust and Lean disagree on the proof expressions")
    require(json.loads(run(CHECK, "elaborate", quoted)) == json.loads(answers.read_text()),
            "quotation changed the certificate")
    run(CHECK, "check-source", ir, canonical)

    def reject(change, error):
        data = json.loads(answers.read_text())
        change(data["answers"])
        run(CHECK, "check", ir, write("bad.json", data), reject=error)

    reject(lambda rows: rows.pop(), "coverage: missing")
    reject(lambda rows: rows.append(rows[0]), "coverage:")
    # A solver can neither replace an authored step by another derivation
    # nor hide an unauthorized instruction in unused evidence.
    reject(lambda rows: rows[0][1]["steps"].append(rows[0][1]["steps"][0]),
           "supplied proof differs")
    reject(lambda rows: rows[-1][1]["steps"].append([0, ["fact", "Int.next_le_of_lt", []]]),
           "not allowed")
    print("Checked scope, policy, induction, all authored steps and untrusted solver answers")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="controls-", dir=ROOT / "target") as path:
        check(Path(path))
