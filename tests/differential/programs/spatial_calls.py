"""Separate proofs of Rust callers and imported contracts over dynamic resources."""
import json
from pathlib import Path
import subprocess
import tempfile

from tests.support.replay import CHECK, ROOT, require, run
from tests.support.staging import rust_env

STORAGE = """
#[alaya::module]
pub mod single {
    #[logic]
    pub fn held(at:fn(Int,Int)->IProp, length:Int, i:Int, old:Int) -> IProp {
        sep(empty(0 <= i && i < length), at(i,old))
    }
    #[logic]
    pub fn after(at:fn(Int,Int)->IProp, i:Int, new:Int, old:Int, v:Int) -> IProp {
        sep(empty(v == old),at(i,new))
    }
}

#[alaya::spatial(old)]
#[requires(single::held(cells(items),items.len(),i,old))]
#[ensures(single::after(cells(items),i,new,old,result))]
pub fn put(items:&mut [u16], i:usize, new:u16) -> u16 {
    let x = items[i];
    items[i]=new;
    x
}
"""

UPDATE = """
#[alaya::module]
pub mod preserved {
    #[logic]
    pub fn before(at:fn(Int,Int)->IProp,n:Int,i:Int,j:Int,first:Int,other:Int)->IProp {
        sep(empty(0 <= i && i < n), sep(at(j,other),at(i,first)))
    }
    #[logic]
    pub fn after(at:fn(Int,Int)->IProp,i:Int,j:Int,first:Int,other:Int,last:Int,out:Int)->IProp {
        sep(empty(out == first),sep(at(i,last),at(j,other)))
    }
}

#[alaya::spatial(first,other)]
#[requires(preserved::before(cells(xs),xs.len(),i,j,first,other))]
#[ensures(preserved::after(cells(xs),i,j,first,other,last,result))]
#[allow(unused_variables)]
pub fn twice(xs:&mut [u16],i:usize,j:usize,mid:u16,last:u16)->u16 {
    let was = storage::put(xs,i,mid);
    storage::put(xs,i,last);
    was
}
"""


def downstream(root):
    def package(name, source, deps=""):
        folder = root / name
        (folder / "src").mkdir(parents=True)
        (folder / "Cargo.toml").write_text(f"""
[package]
name = "{name}"
version = "0.1.0"
edition = "2024"
[dependencies]
alaya = {{ path = "{ROOT}/crates/alaya" }}
{deps}
[package.metadata.alaya.logic]
profile = "bi"
""")
        target = folder / "src/lib.rs"
        target.write_text(source)
        return target

    def verify(reject=None):
        cmd = [ROOT / "target/debug/cargo-alaya", "build", "--lib", "--no-search",
               "--offline", "--deny-unverified", "-p", "update"]
        result = subprocess.run(cmd, cwd=root, env=rust_env(), capture_output=True,
                                text=True, timeout=360)
        output = result.stdout + result.stderr
        require("panic" not in output.lower() and (
            result.returncode == 0 if reject is None else
            result.returncode == 101 and reject in output), (reject, output[-1600:]))

    (root / "Cargo.toml").write_text('[workspace]\nresolver="3"\nmembers=["storage","update"]\n')
    storage = package("storage", STORAGE)
    client = package("update", UPDATE, 'storage = { path = "../storage" }')
    verify()
    artifacts = root / "target/alaya"
    inputs = json.loads((artifacts / "clients/update/lib.json").read_text())
    [open_client] = inputs["clients"]
    [slot] = open_client["slots"]
    require(slot["predicate"][0] == "contract" and "storage::put" not in str(inputs), inputs.keys())
    require({name for name, _ in inputs["libraries"]} == {"storage::single", "update::preserved"},
            "an imported contract lost its library")

    replay = root / "Replay.lean"
    replay.write_text(Path(__file__).with_name("SpatialCalls.lean").read_text())
    run("lean", "-R", root, replay)
    program = json.loads((artifacts / "contracts/update/lib.json").read_text())
    caller = next(f for f in program["functions"] if f["name"] == "update::twice")
    caller["evidence"]["slots"][0]["predicate"] = None
    forged = root / "forged.json"
    forged.write_text(json.dumps(program))
    run(CHECK, "--profile", "bi", "check-program", forged, reject="stale or altered")

    for before, after in [
        ("put(xs,i,last)", "put(xs,j,last)"),
        ("storage::put(xs,i,last);", ""),
        ("was\n}", "mid\n}"),
        ("sep(at(i,last),at(j,other))", "at(i,last)"),
        ("at(j,other),at(i,first)", "at(j,other),at(j,first)"),
        ("0 <= i && i < n", "0 <= i"),
        ("at(j,other)))", "at(j,first)))"),
    ]:
        require(UPDATE.count(before) == 1, before)
        client.write_text(UPDATE.replace(before, after))
        verify("contract verification failed for update::twice")
    client.write_text(UPDATE)
    storage.write_text(STORAGE.replace("items[i]=new;", ""))
    verify("contract verification failed for storage::put")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        downstream(Path(tmp))
    print("Checked separate spatial clients, framed calls, stale slots and incorrect updates.")
