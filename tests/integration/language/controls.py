"""Small counterexamples at the boundary where each error must be rejected."""
import json
from pathlib import Path
import subprocess
import tempfile

from tests.support.replay import CHECK, ELAB, QUOTE, ROOT, SOLVE, KernelBatch, require, run, staged_crate

# A proof of existence is neither an A nor permission to export a local A.
LOWERING = [
    ("""pub fn f(p: Prop, q: Prop, h: proof!(p && q)) -> proof!(p) {
            let (hp, hq, extra) = h; hp
        }""", "expected a conjunction for the remaining proof fields"),
    ("""pub fn f(g: fn(Nat) -> Nat, n: Nat, m: Nat) -> proof!(g(n+m) == g(m+n)) {
            calc! { g(n+m) == g(m+n) by Nat::add_comm(); }
        }""", "ambiguous change in a `by` row"),
    ("""pub fn f(p: Prop, q: Prop, h: proof!(p), eq: proof!(p == q)) -> proof!(q) {
            let x = h.rewrite(eq); x
        }""", "give .rewrite an expected proposition"),
    ("""pub fn f(a: Int, b: Int, ab: proof!(a == b)) -> proof!(a == b) {
            calc! { a == b by auto(); }
        }""", "needs a supplied equality proof"),
    ("""pub fn f(p: Prop, q: Prop, h: proof!(p), eq: proof!(p == q)) -> proof!(q) {
            h.rewrite(eq, eq)
        }""", "unused equality proof"),
    ("""pub fn f(p: Prop, q: Prop, h: proof!(p >>= q)) -> proof!(p ==> q) { h }""",
        "shift assignment is not a logical connective"),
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
    ("""pub fn f<A>(xs: List<A>) -> proof!(xs == xs) {
            match xs {
                Nil => Eq::refl(xs),
                Cons(_, tail) => { let ih = f(xs); Eq::refl(xs) }
            }
        }""", "decreases:"),
]

# These all elaborate and plan. A true final theorem cannot excuse a false
# intermediate assertion, an invalid branch or mismatched endpoints.
REVIEW = [
    ("""pub fn f(n:Int, h:proof!(n < 4611686018427387904))
            -> proof!(n + 1 <= 4611686018427387903) {
            let result = Int::next_le_of_lt(h);
            result
        }""", "target mismatch"),
    ("""pub fn f(p: Prop, q: Prop, r: Prop, h: proof!(p ==> q ==> r))
            -> proof!((p ==> q) ==> r) { h }""", "target mismatch"),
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


def rejected_hole(folder):
    source = folder / "control.rs"
    manifest, env = staged_crate(folder, [source])
    result = subprocess.run(["cargo", "alaya", "--manifest-path", manifest, "--lib",
                             "--offline", "--no-search", "--message-format=json"],
                            cwd=ROOT, env=env, capture_output=True, text=True, timeout=240)
    events = list(map(json.loads, result.stdout.splitlines()))
    require(result.returncode == 101 and events
            and events[-1] == {"reason": "build-finished", "success": False},
            (result.returncode, result.stderr))
    [error] = [m["message"] for m in events
               if m["reason"] == "compiler-message" and m["message"]["level"] == "error"]
    require("unfilled hole" in error["message"], error)
    [span] = error["spans"]
    line = source.read_text().splitlines()[span["line_start"] - 1]
    require(Path(span["file_name"]).samefile(source) and span["is_primary"]
            and line[span["column_start"] - 1:span["column_end"] - 1] == "auto"
            and source.read_bytes()[span["byte_start"]:span["byte_end"]] == b"auto", span)


def check(folder):
    def write(name, data):
        p = folder / name
        p.write_text(data if isinstance(data, str) else json.dumps(data))
        return p

    profile = write("profile.json", run(CHECK, "catalog"))
    batch = KernelBatch()

    def lower(body, reject=None, name="book.json"):
        source = write("control.rs", "#[alaya::module]\npub mod controls {\n" + body + "\n}\n")
        data = run(ELAB, profile, source, reject=reject)
        if reject is None:
            return write(name, data)

    # Require explicit evidence after local orientation and argument inference.
    batch.add("check", "--no-search", lower("""
        pub fn high(n:Int, h:proof!(n < 4611686018427387904))
                -> proof!(n + 1 <= 4611686018427387904) {
            Int::next_le_of_lt(h)
        }
        pub fn mixed(a: Nat, b: Nat, c: Nat, d: Nat, ab: proof!(a == b), cd: proof!(c == d))
                -> proof!(a+d == b+c) {
            calc! { a+d == b+c by ab, cd; }
        }
        pub fn cast(a: Nat, b: Nat, c: Nat, d: Nat,
                    ab: proof!(a == b), cd: proof!(c == d), h: proof!(a == d))
                -> proof!(b == c) {
            h.rewrite(ab, cd)
        }
        pub fn commute(g: fn(Nat) -> Nat, n: Nat, m: Nat) -> proof!(g(n+m) == g(m+n)) {
            calc! { g(n+m) == g(m+n) by Nat::add_comm(m,n); }
        }
        pub fn connect(p: Prop, q: Prop, r: Prop, h: proof!(p ==> q ==> r))
                -> proof!(Imp(p, Imp(q, r))) {
            assert!(p ==> (q ==> r), h);
            h
        }""", name="direct.json"))
    for body, error in LOWERING:
        lower(body, error)
    for body, error in PLANNING:
        run(CHECK, "plan", lower(body), reject=error)
    for i, (body, error) in enumerate(REVIEW):
        batch.add("check", "--no-search", lower(body, name=f"review-{i}.json"), reject=error)

    ir = lower("""pub fn f(p: Prop, h: proof!(p)) -> proof!(And(p, p)) {
        assert!(p, h);
        (h, /* 证据 */ auto())
    }""")
    # A multibyte comment makes the source column differ from the byte offset.
    rejected_hole(folder)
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
    batch.add("check-source", ir, canonical)

    def reject(name, change, error):
        data = json.loads(answers.read_text())
        change(data["answers"])
        batch.add("check", ir, write(f"{name}.json", data), reject=error)

    reject("missing", lambda rows: rows.pop(), "coverage: missing")
    reject("duplicate", lambda rows: rows.append(rows[0]), "coverage:")
    # A solver can neither replace an authored step by another derivation
    # nor hide an unauthorized instruction in unused evidence.
    reject("replaced", lambda rows: rows[0][1]["steps"].append(rows[0][1]["steps"][0]),
           "supplied proof differs")
    reject("unauthorized", lambda rows: rows[-1][1]["steps"].append([0, ["fact", "Int.next_le_of_lt", []]]),
           "not allowed")
    batch.check(folder)
    print("Checked scope, policy, induction, all authored steps and untrusted solver answers")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="controls-", dir=ROOT / "target") as path:
        check(Path(path))
