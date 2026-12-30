"""Mixed induction and BI in Cargo projects, then independent Lean replay."""
import json
from pathlib import Path
import shutil
import tempfile

from tests.support.replay import ROOT, CHECK, ELAB, require, run
from tests.support.staging import rust_env


# Change both the mathematical operation and the spatial predicate. No
# addresses, equality of endpoints, append or existential nodes are involved.
INVENTORY = """#[alaya::module]
pub mod inventory {
    #[logic]
    fn project<A,B>(items: List<A>, f: fn(A)->B) -> List<B> {
        match items {
            Nil => nil(),
            Cons(v, tail) => cons(f(v), project(tail,f)),
        }
    }

    #[logic]
    fn contents<A>(p: fn(A)->IProp, items: List<A>) -> IProp {
        match items {
            Nil => emp(),
            Cons(v, tail) => sep(p(v), contents(p,tail)),
        }
    }

    pub fn projection<A,B>(v:A, tail:List<A>, f:fn(A)->B)
        -> proof!(project(cons(v,tail),f) == cons(f(v),project(tail,f))) {
        Eq::compute()
    }

    #[decreases(items)]
    pub fn convert<A,B>(items: List<A>, p:fn(A)->IProp, q:fn(B)->IProp, f:fn(A)->B,
        one:fn(t:A)->proof!(entails(p(t),q(f(t)))))
        -> proof!(entails(contents(p,items), contents(q,project(items,f)))) {
        match items {
            Nil => |h| {
                let nil_case: proof!(project(items,f) == nil()) = Eq::compute();
                let unit = unfold(h);
                rewrite(nil_case, fold(unit))
            },
            Cons(value,tail) => |h| {
                let (head, rest) = unfold(h);
                let mapped = f(value);
                let step: proof!(entails(p(value),q(mapped))) = |part| {
                    let done = apply(one(value),part);
                    done
                };
                let first = apply(step,head);
                let suffix = apply(convert(tail,p,q,f,one),rest);
                rewrite(projection(value,tail,f), fold((first,suffix)))
            }
        }
    }
}"""

MUTATIONS = [
    ("segment(cell, next, y, tail)", "segment(cell, next, y, xs)", "recursive call must use the tail"),
    ("join_segments(cell, next, y, z, tail, ys)", "join_segments(cell, next, y, z, xs, ys)", "expected sep(segment(cell, next, y, xs)"),
    ("join_segments(cell, next, y, z, tail, ys)", "join_segments(cell, x, y, z, tail, ys)", "expected sep(segment(cell, x, y, tail)"),
    ("apply(ih, rest, right)", "apply(ih, rest, rest)", "selected twice"),
    ("empty(x == y)", "pure(x == y)", "unaccounted spatial inputs"),
    ("witness(next, (first, suffix))", "witness(x, (first, suffix))", "exact mismatch"),
    ("rewrite(same, right)", "rewrite(Eq::refl(y), right)", "equality does not rewrite"),
    ("let same = learn(end);", "let next = Eq::refl(next); let same = learn(end);", "unknown value next"),
    ("let suffix = apply(ih, rest, right);", "let suffix = apply(ih, rest, right); let bad = apply(ih, rest, right);", "already consumed"),
    ("let (m, (prefix, suffix)) = unpack(parts);", "let (m, (prefix, suffix)) = unpack(parts); let dup = destruct(prefix);", "already consumed"),
]


def project(cwd, *target):
    result = run(ROOT / "target/debug/cargo-alaya", "build", "--offline", "--no-search",
                 "--deny-unverified", "--message-format=json", *target, cwd=cwd, env=rust_env())
    [file] = [Path(e["filename"]) for e in map(json.loads, result.splitlines())
              if e["reason"] == "alaya-artifact" and "interfaces" in Path(e["filename"]).parts]
    [unit] = json.loads(file.read_text())["modules"]
    require(unit["evidence"] is None, "unexpected search evidence")
    return unit["program"]


def mixed(work):
    source = work / "src/lib.rs"
    source.parent.mkdir()
    (work / "Cargo.toml").write_text(f"""
[workspace]
[package]
name = "downstream-inventory"
version = "0.1.0"
edition = "2024"
[dependencies]
alaya = {{ path = "{ROOT}/crates/alaya" }}
[package.metadata.alaya.logic]
profile = "bi"
""")
    source.write_text(INVENTORY)
    inventory = project(work, "--lib")
    require(len(inventory["programs"]) == 2, "missing ordinary or spatial theorem")
    example = ROOT / "examples/proof-mode"
    segments = project(example, "--locked", "--example", "segments")
    data = work / "segments.json"
    data.write_text(json.dumps(segments))
    book = work / "SegmentBook.lean"
    shutil.copyfile(Path(__file__).with_name(book.name), book)
    run("lean", "-R", work, book)

    checker = [CHECK, "--profile", "bi"]
    catalog = work / "catalog.json"
    catalog.write_text(run(*checker, "catalog"))
    raw = (example / "examples/segments.rs").read_text()
    text = raw[raw.index("#[alaya::module]"):raw.index("fn main()")]
    for before, after, reason in MUTATIONS:
        require(before in text, before)
        source.write_text(text.replace(before, after))
        run(ELAB, catalog, source, reject=reason)

    source.write_text(INVENTORY.replace("cons(f(v),project(tail,f))", "project(tail,f)"))
    run(ELAB, catalog, source, reject="constructor equation does not give this result")

    # The conclusion is reflexive even if we remove the recursive call.
    # Lean must still reject its application to the unchanged scrutinee.
    source.write_text("""#[alaya::module] pub mod invalid {
        #[decreases(xs)]
        pub fn repeat<T>(xs:List<T>,p:IProp) -> proof!(entails(p,p)) {
            match xs {
                Nil => |h| h,
                Cons(x, tail) => |h| {
                    let ih = repeat(xs,p);
                    let out = apply(ih,h);
                    out
                }
            }
        }
    }""")
    data.write_text(run(ELAB, catalog, source))
    run(*checker, "check", "--no-search", data, reject="requires a recursive field")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        mixed(Path(tmp))
    print("Checked mixed induction, abstract cells, projections and rejected malformed proofs.")
