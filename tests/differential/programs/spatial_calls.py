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


def package(root, name, source, deps=""):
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


def verify(root, selected, reject=None):
    cmd = [ROOT / "target/debug/cargo-alaya", "build", "--lib", "--no-search",
           "--offline", "--deny-unverified", "-p", selected]
    result = subprocess.run(cmd, cwd=root, env=rust_env(), capture_output=True,
                            text=True, timeout=360)
    output = result.stdout + result.stderr
    require("panic" not in output.lower() and (
        result.returncode == 0 if reject is None else
        result.returncode == 101 and reject in output), (reject, output[-1600:]))


def downstream(root):
    (root / "Cargo.toml").write_text('[workspace]\nresolver="3"\nmembers=["storage","update"]\n')
    storage = package(root, "storage", STORAGE)
    client = package(root, "update", UPDATE, 'storage = { path = "../storage" }')
    verify(root, "update")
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
        verify(root, "update", "contract verification failed for update::twice")
    client.write_text(UPDATE)
    storage.write_text(STORAGE.replace("items[i]=new;", ""))
    verify(root, "update", "contract verification failed for storage::put")


def abstract_operations(root):
    # The operation and its client are verified before any provider exists.
    predicates, put = STORAGE.split("#[alaya::spatial(old)]")
    put = "#[alaya::spatial(old)]" + put
    parameter = """
        #[spatial(prior)]
        #[requires(single::held(cells(s),s.len(),k,prior))]
        #[ensures(single::after(cells(s),k,v,prior,result))]
        change:fn(s:&mut [u16],k:usize,v:u16)->u16"""
    client = predicates + UPDATE.replace("last:u16)", "last:u16," + parameter + ")")
    client = client.replace("storage::put", "change")
    manifest = root / "Cargo.toml"
    manifest.write_text('[workspace]\nresolver="3"\nmembers=["policy"]\n')
    source = package(root, "policy", client)
    verify(root, "policy")
    artifacts = root / "target/alaya"
    inputs = json.loads((artifacts / "clients/policy/lib.json").read_text())
    [proof] = inputs["clients"]
    require("identity" not in str(inputs) and "bindings" not in str(inputs)
            and proof["operations"] == [[5, proof["slots"][0]]], proof.keys())
    source.write_text(client.replace("change(xs,i,last)", "change(xs,j,last)"))
    verify(root, "policy", "contract verification failed for policy::twice")
    source.write_text(client)

    wrapper = """
#[alaya::spatial(a,b)]
#[requires(preserved::before(cells(xs),xs.len(),i,j,a,b))]
#[ensures(preserved::after(cells(xs),i,j,a,b,last,result))]
pub fn use_one(xs:&mut [u16],i:usize,j:usize,mid:u16,last:u16)->u16 {
    policy::twice(xs,i,j,mid,last,put)
}
"""
    alternate = put.replace("fn put", "fn replace").replace("items[i]=new;", "items[i]=0; items[i]=new;")
    both = ("use policy::{single,preserved};\n" + put + alternate + wrapper
            + wrapper.replace("use_one", "use_other").replace("last,put", "last,replace"))
    closed = package(root, "closed", both, 'policy = { path = "../policy" }')
    manifest.write_text('[workspace]\nresolver="3"\nmembers=["policy","closed"]\n')
    verify(root, "closed")
    linked = json.loads((artifacts / "clients/closed/lib.json").read_text())
    require([c for c in linked["clients"] if c["name"] == "policy::twice"] == [proof],
            "a concrete implementation changed the abstract proof inputs")

    # The bad provider is valid for its own specification, even with the
    # same result as the operation. The promised resource is different.
    unchanged = put.replace("i,new,old,result", "i,old,old,result").replace("items[i]=new;", "")
    closed.write_text("use policy::{single,preserved};\n" + unchanged + wrapper)
    verify(root, "closed", "does not satisfy the spatial operation contract")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        downstream(Path(tmp))
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        abstract_operations(Path(tmp))
    print("Checked separate spatial clients, framed calls, stale slots and incorrect updates.")
