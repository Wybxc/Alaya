"""General assertions over a separately built Rust crate, with and without a frame."""
import json
from pathlib import Path
import subprocess
import tempfile

from tests.support.replay import ROOT, CHECK, require, run
from tests.support.staging import rust_env

EXCHANGE = """
#[alaya::module]
pub mod pair {
    #[logic]
    pub fn available(at: fn(Int,Int) -> IProp, len: Int, x:Int, y:Int, a:Int, b:Int) -> IProp {
        sep(empty(0 <= x && x < len), sep(empty(0 <= y && y < len), sep(at(y,b),at(x,a))))
    }
    #[logic]
    pub fn placed(at: fn(Int,Int) -> IProp, index:Int, value:Int) -> IProp {
        at(index,value)
    }
    #[logic]
    pub fn swapped(at: fn(Int,Int) -> IProp, x:Int, y:Int, a:Int, b:Int, out:Int) -> IProp {
        sep(empty(out == a),sep(at(y,a),at(x,b)))
    }
    pub fn exact(at: fn(Int,Int) -> IProp, i:Int, v:Int)
        -> proof!(entails(at(i,v),placed(at,i,v))) {
        |old| fold(old)
    }
}

#[alaya::spatial(a,b)]
#[requires(pair::available(cells(items), items.len(), x, y, a, b))]
#[ensures(pair::swapped(cells(items), x, y, a, b, result))]
pub fn exchange(items: &mut [u32], x: usize, y: usize) -> u32 {
    let first = items[x];
    let second = items[y];
    items[x] = second;
    alaya::proof! { checkpoint!(pair::placed(cells(items), x, b), pair::exact); }
    items[y] = first;
    first
}
"""

# The two scalar results come from distinct indexed reads. The u32 bound
# must come from the real load, and the explicit rule uses the first cut.
MIXED = EXCHANGE.replace("    items[x] = second;", """
    alaya::proof! {
        let read: proof!(first < 4294967296) = auto();
        checkpoint!(pair::placed(cells(items), x, a), pair::exact);
        assert!(first < 4294967296, read);
        checkpoint!(pair::placed(cells(items), y, b));
        assert!(first + 1 <= 4294967296, Int::next_le_of_lt(read));
        assert!((second + 0) + 0 == second, {
            let last = Int::add_zero(second);
            Eq::trans(Int::add_zero(second + 0), last)
        });
    }
    items[x] = second;""")

CHECK_EXCHANGE = """
import Svr.Verification.Check
import Svr.DependencyAudit
import Alaya.BI.Basis

namespace HeldAside
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
run_cmd Svr.Verification.checkFile Alaya.BI.profile "exchange.json"
run_meta do
  let book := Lean.Name.num `HeldAside.AlayaProof BOOK_NUMBER
  Svr.DependencyAudit.check [``checked.«independent::exchange».spatial]
    [book ++ `exact, ``Svr.Verification.Assertions.throughFrame, ``Alaya.BI.localCut,
     ``Svr.Verification.Assertions.mathematicalCut, ``Svr.VC.applyGiven,
     ``Alaya.Language.Standard.nextBound, ``Alaya.Proof.Catalog.intAddZero,
     ``Alaya.BI.prepare, ``Alaya.BI.resume, ``Svr.Logic.Spatial.Executes.store] []
  Alaya.Language.audit [``checked.«independent::exchange».spatial]
end HeldAside
"""


def downstream(work):
    (work / "src").mkdir()
    (work / "Cargo.toml").write_text(f"""
[workspace]
[package]
name = "independent"
version = "0.1.0"
edition = "2024"
[dependencies]
alaya = {{ path = "{ROOT}/crates/alaya" }}
[package.metadata.alaya.logic]
profile = "bi"
""")

    def verify(source, reject=None, name="exchange"):
        (work / "src/lib.rs").write_text(source)
        cmd = [ROOT / "target/debug/cargo-alaya", "build", "--lib", "--no-search",
               "--offline", "--deny-unverified"]
        proc = subprocess.run(cmd, cwd=work, env=rust_env(), capture_output=True,
                              text=True, timeout=360)
        output = proc.stdout + proc.stderr
        if reject is None:
            require(f"Verified contract of independent::{name}" in proc.stderr, output[-1200:])
        require("panic" not in output.lower() and (
            proc.returncode == 0 if reject is None else
            proc.returncode == 101 and reject in output), (reject, output[-1600:]))

    artifact = work / "target/alaya/contracts/independent/lib.json"
    # A spatial precondition rules out both a direct and an abstract
    # WP-only call. Both calls become reachable if the branch is inverted.
    guarded = """
#[alaya::module]
pub mod check {
    #[logic]
    pub fn first(at:fn(Int,Int)->IProp, len:Int, v:Int) -> IProp {
        sep(empty(0 < len), at(0,v))
    }
}
pub fn stall() { loop {} }

#[alaya::total]
#[alaya::spatial(value)]
#[requires(check::first(cells(xs), xs.len(), value))]
#[ensures(check::first(cells(xs), xs.len(), value))]
#[ensures(result == 1)]
pub fn skip(xs:&mut [u16]) -> u16 {
    if xs.is_empty() { stall(); }
    1
}
#[alaya::spatial(value)]
#[requires(check::first(cells(xs), xs.len(), value))]
#[ensures(check::first(cells(xs), xs.len(), value))]
#[ensures(result == 1)]
pub fn via(xs:&mut [u16], #[requires(true)] #[ensures(true)] op:fn()) -> u16 {
    if xs.is_empty() { op(); }
    1
}
"""
    verify(guarded, name="skip")

    def guarantees():
        return {f["name"]: f["evidence"]["public"]["correctness"]
                for f in json.loads(artifact.read_bytes())["functions"]}

    modes = guarantees()
    require(modes == {"independent::stall": "partial", "independent::skip": "total",
                      "independent::via": "total"}, modes)
    verify(guarded.replace("if xs.is_empty()", "if !xs.is_empty()", 1),
           "only guarantees partial correctness")
    verify(guarded.replace("if xs.is_empty() { op(); }", "if !xs.is_empty() { op(); }"), name="via")
    modes = guarantees()
    require(modes["independent::via"] == "partial", modes)

    mixed = (ROOT / "examples/proof-mode/examples/mixed.rs").read_text().split("fn main()")[0]
    definitions, provider, callback, _ = mixed.split("#[alaya::total]")
    operation = definitions + "#[alaya::total]" + callback
    for source, changed, error in [
        ("    #[total]", "", "only guarantees partial correctness"),
        ("    put(data, i, count, value);", "", "cannot establish the spatial conclusion"),
        ("    prior\n}", "    0\n}", "cannot establish the spatial conclusion"),
        ("<= u16::MAX - 2", "< u16::MAX", "cannot establish the spatial conclusion"),
        ("old(*count)+1", "old(*count)+2", "cannot establish the spatial conclusion"),
    ]:
        require(operation.count(source) == 1, source)
        verify(operation.replace(source, changed), error)
    mixed = definitions + "#[alaya::total]" + provider.split("///")[0]
    verify(mixed, name="replace")
    for source, changed, error in [
        ("old(*count)+1", "old(*count)+2", "cannot establish the spatial conclusion"),
        ("data[i] = value;", "data[i] = 55;", "cannot establish the spatial conclusion"),
        ("#[requires(i < data.len())]", "", "unproved bound"),
        ("#[requires(*count < u16::MAX)]", "", "cannot establish the spatial conclusion"),
        ("#[alaya::ensures(*cur == old(*cur) + 1)]", "", "unproved field assertion"),
        ("*cur += 1;", "loop {}", "only guarantees partial correctness"),
        ("own(*count)", "sep(own(*count), own(*count))", "overlap on the same field"),
        ("own(*count)", "own(i)", "must select distinct, nonempty borrowed fields"),
        ("before + 1), auto()", "before + 2), auto()", "unproved field assertion"),
        ("contents::flip(points_to(*count, before + 1), own(i))",
         "contents::flip(own(i), points_to(*count, before + 1))",
         "does not establish the requested spatial entailment"),
    ]:
        require(mixed.count(source) == 1, source)
        verify(mixed.replace(source, changed), error)
    loop = (ROOT / "examples/proof-mode/examples/mixed_loop.rs").read_text().split("fn main()")[0]
    verify(loop.replace("#[decreases(limit - done)]", ""), name="fill")
    [body] = json.loads(artifact.read_bytes())["functions"]
    require(body["evidence"]["public"]["correctness"] == "total", body["evidence"])
    for source, changed, error in [
        ("#[requires(!data.is_empty())]", "", "unproved bound"),
        ("limit - done", "done", "invariant or decrease"),
        ("*count += 1;", "", "preservation or exit failed"),
        ("data[0] = done;", "data[0] = 0;", "preservation or exit failed"),
        ("done <= limit", "done < limit", "from the spatial precondition"),
        ("points_to(*count, done)", "sep(points_to(*count, done), own(*count))",
         "overlap on the same field"),
    ]:
        require(loop.count(source) == 1, source)
        verify(loop.replace(source, changed), error)
    verify(loop.replace("#[alaya::total]", "").replace("limit - done", "0"),
           "invariant or decrease")
    service = (ROOT / "examples/proof-mode/examples/serve.rs").read_text().split("fn main()")[0]
    verify(service, name="serve")
    providers = json.loads(artifact.read_bytes())["functions"]
    require({f["name"] for f in providers} == {"independent::serve", "independent::read_or_serve"},
            [f["name"] for f in providers])
    for body in providers:
        require(body["evidence"]["public"]["correctness"] == "partial", body["evidence"])
    verify(service.replace("mode == 0 && result == 0", "mode == 1 && result == 0"),
           "contract verification failed for independent::read_or_serve")
    verify("\n#[alaya::total]\n#[alaya::spatial]".join(service.rsplit("#[alaya::spatial]", 1)),
           "total correctness")
    verify(service.replace("#[alaya::spatial]", "#[alaya::total]\n#[alaya::spatial]"),
           "total correctness")
    verify(service.replace("data[0] = 0;", "data[0] = 2;"), "preservation or exit failed")
    verify(service.replace("data[0] = 1;", "data[1] = 1;"), "preservation or exit failed")
    verify(MIXED)
    artifact_text = artifact.read_text()
    data = json.loads(artifact_text)
    [function] = data["functions"]
    require(function["name"] == "independent::exchange", function["name"])
    require(len(function["proofs"]) == 3, function["proofs"])
    mixed = function["proofs"][1]
    require(mixed[0] == "proof", mixed)
    kinds = [step[1][0] if isinstance(step[1], list) else step[1] for step in mixed[3]]
    require(kinds == ["auto", "checkpoint", "exact", "checkpoint", "theorem", "theorem"], kinds)
    [book] = [i for i, (owner, _) in enumerate(data["libraries"]) if owner == "independent::pair"]
    file = work / "exchange.json"
    file.write_text(artifact_text)
    check = work / "Exchange.lean"
    check.write_text(CHECK_EXCHANGE.replace("BOOK_NUMBER", str(book)))
    run("lean", "-R", work, check)

    for before, after in [
        ("items[y] = first;", ""),
        ("items[x] = second;", "items[x] = first;"),
        ("items[x] = second;", "items[y] = second;"),
        ("items[y] = first;\n    first", "items[y] = first;\n    second"),
        ("cells(items), x, b), pair::exact", "cells(items), x, a), pair::exact"),
        ("0 <= y && y < len", "0 <= y"),
        ("sep(at(y,b),at(x,a))", "sep(at(x,a),at(x,a))"),
        ("sep(at(y,a),at(x,b))", "at(x,b)"),
        ("cells(items), x, b), pair::exact", "cells(items), x, b), pair::exact, pair::exact"),
    ]:
        require(EXCHANGE.count(before) == 1, before)
        verify(EXCHANGE.replace(before, after), "contract verification failed for independent::exchange")

    for before, after, error in [
        ("cells(items), x, a), pair::exact", "cells(items), x, b), pair::exact", "proof! at"),
        ("cells(items), y, b));", "cells(items), y, a));", "proof! at"),
        ("cells(items), y, b));", "cells(items), y, result));", "result requires a scalar postcondition"),
        ("Int::next_le_of_lt(read)", "Int::le_refl(first)", "target mismatch"),
        ("let last = Int::add_zero(second)", "let last = Int::add_zero(first)", "unknown value first"),
        ("4294967296", "4294967295", "unproved local assertion"),
        ("proof!(first < 4294967296) = auto()", "proof!(first < 4294967296) = _", "open VC"),
    ]:
        require(before in MIXED, before)
        verify(MIXED.replace(before, after), error)

    # The same function is safe without the local claims. A different
    # observation cannot instantiate even a reflexive mathematical lemma.
    altered = json.loads(artifact_text)
    steps = altered["functions"][0]["proofs"][1][3]
    first, second = (step[1][3][0] for step in steps if isinstance(step[1], list)
                     and step[1][0] == "theorem")
    require(first != second, steps)
    steps[-1][1][3][0] = first
    file.write_text(json.dumps(altered))
    run(CHECK, "--profile", "bi", "check-program", file, reject="does not prove this local claim")

    # A bad explicit rule must fail even though no rule is necessary.
    verify(EXCHANGE.replace(", pair::exact", ""))
    verify(EXCHANGE.replace(", pair::exact", ", pair::available"), "does not export")
    # The public summary may not leak a mismatched observation to its clients.
    function["evidence"]["public"]["predicate"] = None
    file.write_text(json.dumps(data))
    run(CHECK, "--profile", "bi", "check-program", file, reject="stale or altered")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        downstream(Path(tmp))
    print("Checked downstream spatial predicates, framed checkpoints and invalid updates.")
