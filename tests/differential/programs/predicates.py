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

CHECK_EXCHANGE = """
import Svr.Verification.Check
import Svr.DependencyAudit
import Alaya.BI.Basis

namespace HeldAside
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
run_cmd Svr.Verification.checkFile Alaya.BI.profile "exchange.json"
run_meta do
  let book := Lean.Name.num `HeldAside.AlayaProof 0
  Svr.DependencyAudit.check [``checked.«independent::exchange».spatial]
    [book ++ `exact, ``Svr.Verification.Assertions.throughFrame, ``Alaya.BI.localCut,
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

    def verify(source, reject=None):
        (work / "src/lib.rs").write_text(source)
        cmd = [ROOT / "target/debug/cargo-alaya", "build", "--lib", "--no-search",
               "--offline", "--deny-unverified"]
        proc = subprocess.run(cmd, cwd=work, env=rust_env(), capture_output=True,
                              text=True, timeout=360)
        output = proc.stdout + proc.stderr
        require("panic" not in output.lower() and (
            proc.returncode == 0 if reject is None else
            proc.returncode == 101 and reject in output), (reject, output[-1600:]))

    verify(EXCHANGE)
    artifact = work / "target/alaya/contracts/independent/lib.json"
    data = json.loads(artifact.read_text())
    [function] = data["functions"]
    require(function["name"] == "independent::exchange", function["name"])
    require(len(function["proofs"]) == 2, function["proofs"])
    file = work / "exchange.json"
    file.write_text(artifact.read_text())
    check = work / "Exchange.lean"
    check.write_text(CHECK_EXCHANGE)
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
