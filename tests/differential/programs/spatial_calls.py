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


def shared_slices(root):
    """Two readers may share a base. Each occurrence in a separating
    precondition must still be discharged, and write access cannot be forged."""
    (root / "Cargo.toml").write_text('[workspace]\nresolver="3"\nmembers=["views"]\n')
    code = (ROOT / "examples/proof-mode/examples/shared_slices.rs").read_text().split("fn main()")[0]
    source = package(root, "views", code)
    verify(root, "views")
    program = root / "target/alaya/contracts/views/lib.json"
    proposal = root / "bad.json"

    def mutate(write):
        data = json.loads(program.read_text())
        f = next(f for f in data["functions"] if f["name"] == "views::exchange")
        body = f["body"]
        kind = body["signature"]["parameters"][0]["kind"]
        require(kind[0] == "slice" and not kind[2], kind)
        kind[2] = True
        if not write:
            call = next(b["terminator"] for b in body["blocks"] if b["terminator"][0] == "call")
            [mode, holder] = call[2][0]
            require(mode == "shared", call)
            body["locals"][holder-1-len(body["signature"]["parameters"])]["kind"][2] = False
        proposal.write_text(json.dumps(data))
        run("lake", "env", CHECK, "--profile", "bi", "check-program", proposal,
            reject="write through a shared slice" if write else "gains write access")

    mutate(True)
    mutate(False)
    one_cell = """
#[alaya::module]
pub mod one {
    #[logic]
    pub fn cell(at:fn(Int,Int)->IProp, i:Int, x:Int)->IProp { at(i,x) }
}
#[alaya::total]
#[alaya::spatial(x)]
#[requires(i < s.len())]
#[requires(one::cell(cells(s), i, x))]
#[ensures(one::cell(cells(s), i, x))]
pub fn duplicate(s:&[u16], i:usize) { let _ = read_pair(s, s, i, i); }
"""
    source.write_text(code + one_cell)
    verify(root, "views", "cannot satisfy the spatial precondition")
    # Reusing a read permission sequentially is legal.
    source.write_text(code + one_cell.replace("let _ = read_pair(s, s, i, i);",
                                               "let r=s; let a=r[i]; assert!(a==s[i]);"))
    verify(root, "views")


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


# The provider needs a projection of the ghost pair. The bounds and
# the returned equality occur at different depths in the two products.
PROJECTED = """
#[alaya::module]
pub mod cellspec {
    #[logic]
    pub fn single(at:fn(Int,Int)->IProp, n:Int, x:Int, a:Int) -> IProp {
        sep(at(x,a), empty(0 <= x && x < n))
    }
    #[logic]
    pub fn changed(at:fn(Int,Int)->IProp, x:Int, a:Int, v:Int, r:Int) -> IProp {
        sep(at(x,v), empty(r == a))
    }
    #[logic]
    pub fn two(at:fn(Int,Int)->IProp, n:Int, x:Int, y:Int, a:Int, b:Int) -> IProp {
        sep(sep(at(y,b),empty(0 <= x && x < n)),at(x,a))
    }
    #[logic]
    pub fn kept(at:fn(Int,Int)->IProp, x:Int, y:Int, a:Int, b:Int, v:Int, r:Int) -> IProp {
        sep(sep(at(x,v),at(y,b)),empty(a == r))
    }
}

#[alaya::spatial(a,b)]
#[requires(cellspec::two(cells(buf),buf.len(),x,y,a,b))]
#[ensures(cellspec::kept(cells(buf),x,y,a,b,v,result))]
pub fn abstract_call(buf:&mut [u16],x:usize,y:usize,v:u16,
    #[spatial(right,left)]
    #[requires(cellspec::two(cells(s),s.len(),i,j,left,right))]
    #[ensures(cellspec::kept(cells(s),i,j,left,right,value,result))]
    op: fn(s:&mut [u16],i:usize,j:usize,value:u16)->u16
) -> u16 {
    op(buf,x,y,v)
}
#[alaya::spatial(old)]
#[requires(cellspec::single(cells(buf),buf.len(),x,old))]
#[ensures(cellspec::changed(cells(buf),x,old,v,result))]
pub fn implementation(buf:&mut [u16], x:usize, _y:usize, v:u16) -> u16 {
    let prior=buf[x];
    buf[x]=v;
    prior
}

#[alaya::spatial(a,b)]
#[requires(cellspec::two(cells(buf),buf.len(),x,y,a,b))]
#[ensures(cellspec::kept(cells(buf),x,y,a,b,v,result))]
pub fn invoke(buf:&mut [u16],x:usize,y:usize,v:u16)->u16 {
    abstract_call(buf,x,y,v,implementation)
}
"""


def projections(root):
    (root / "Cargo.toml").write_text('[workspace]\nresolver="3"\nmembers=["projection"]\n')
    source = package(root, "projection", PROJECTED)
    verify(root, "projection")
    replay = root / "Projection.lean"
    replay.write_text(Path(__file__).with_name(replay.name).read_text())
    run("lean", "-R", root, replay)

    # A stronger input requirement and a claim about the other cell both
    # leave the individual function bodies provable. Linking must fail.
    for before, after in [
        ("empty(0 <= x && x < n))", "empty(0 < x && x < n))"),
        ("empty(a == r)", "empty(b == r)"),
    ]:
        require(before in PROJECTED, before)
        source.write_text(PROJECTED.replace(before, after, 1))
        verify(root, "projection", "does not satisfy the spatial operation contract")

    # Proving a pure conjunct cannot justify losing the other cell.
    source.write_text(PROJECTED.replace("sep(at(x,v),at(y,b))", "at(x,v)"))
    verify(root, "projection", "does not satisfy the spatial operation contract")


# An empty fact requires a proof and the separating unit. The caller
# of id has a live cell and has to frame it across both the cut and call.
PURE = """
#[alaya::module]
pub mod witness {
    #[logic]
    pub fn positive(i:Int) -> IProp { empty(0 <= i) }
    #[logic]
    pub fn same(i:Int,r:Int) -> IProp { empty(i == r) }
    #[logic]
    pub fn entry(at:fn(Int,Int)->IProp, x:Int,v:Int) -> IProp { at(x,v) }
    #[logic]
    pub fn kept(at:fn(Int,Int)->IProp, x:Int, v:Int, i:Int, r:Int) -> IProp {
        sep(at(x,v),empty(i == r))
    }
}
#[alaya::spatial]
#[requires(witness::positive(x))]
#[ensures(witness::same(x,result))]
pub fn id(x:u16) -> u16 { x }
#[alaya::spatial(v)]
#[requires(witness::entry(cells(buf),x,v))]
#[ensures(witness::kept(cells(buf),x,v,i,result))]
#[allow(unused_variables)]
pub fn framed(buf: &mut [u16], x:usize,i:u16) -> u16 {
    alaya::proof! { checkpoint!(witness::positive(i)); }
    id(i)
}
"""

# Matching the first cell eagerly would assign j := i and leave no
# occurrence for the second argument. The correct instantiation takes
# the other cell first.
CHOICES = """
#[alaya::module]
pub mod predicates {
    #[logic]
    pub fn pair(at:fn(Int,Int)->IProp, x:Int,a:Int, y:Int,b:Int) -> IProp {
        sep(at(x,a),at(y,b))
    }
}
#[alaya::spatial(j,b,a)]
#[requires(predicates::pair(cells(buf),j,b,i,a))]
#[ensures(predicates::pair(cells(buf),j,b,i,a))]
#[allow(unused_variables)]
pub fn both(buf:&mut [u16],i:usize) {}

#[alaya::spatial(a,b)]
#[requires(predicates::pair(cells(buf),i,a,j,b))]
#[ensures(predicates::pair(cells(buf),i,a,j,b))]
#[allow(unused_variables)]
pub fn use_both(buf:&mut [u16], i:usize,j:usize) {
    both(buf,i)
}
"""


def choices(root):
    (root / "Cargo.toml").write_text('[workspace]\nresolver="3"\nmembers=["choices"]\n')
    source = package(root, "choices", PURE + CHOICES)
    verify(root, "choices")
    for code, reason in [
        (PURE.replace("empty(0 <= i)", "empty(1 <= i)"), "proof! at"),
        (PURE.replace("empty(i == r)", "empty(i + 1 == r)"), "contract verification failed for choices::id"),
        (PURE.replace("sep(at(x,v),empty(i == r))", "empty(i == r)"),
         "contract verification failed for choices::framed"),
        (CHOICES.replace("spatial(j,b,a)", "spatial(b,a)").replace(",j,b,i,a", ",i,b,i,a"),
         "cannot satisfy the spatial precondition"),
        (CHOICES.replace("both(buf,i)", "both(buf,0)"), "cannot satisfy the spatial precondition"),
    ]:
        source.write_text(code)
        verify(root, "choices", reason)


RESTORE = """
#[alaya::module]
pub mod guard {
    #[logic]
    pub fn loan(at: fn(Int, Int) -> IProp, value: Int) -> IProp {
        sep(at(0,0), wand(at(0,value), emp()))
    }
    #[logic]
    pub fn closed(value: Int) -> IProp { empty(value == value) }
}

#[alaya::total]
#[alaya::spatial]
#[requires(!data.is_empty())]
#[requires(x == expected)]
#[requires(guard::loan(cells(data), expected))]
#[ensures(guard::closed(expected))]
pub fn restore(data:&mut [u16], x:u16, expected:u16) {
    let _ = expected;
    data[0] = x;
}
"""

FINAL = """
#[alaya::module]
pub mod states {
    #[logic]
    pub fn same(a: Int, b: Int) -> IProp { empty(a == b) }
    #[logic]
    pub fn written(start: Int, end: Int, value: Int, r: Int) -> IProp {
        sep(empty(r == start), empty(end == value))
    }
}

#[alaya::spatial]
#[requires(states::same(value, value))]
#[ensures(states::written(pair.1, final_value(pair.1), value, result))]
pub fn update(value: u16, pair: &mut (u16,u16)) -> u16 {
    let saved = pair.1;
    pair.1 = value;
    saved
}
"""


def final_fields(root):
    (root / "Cargo.toml").write_text('[workspace]\nresolver="3"\nmembers=["loans"]\n')
    source = package(root, "loans", RESTORE)
    verify(root, "loans")
    source.write_text(RESTORE.replace("#[requires(x == expected)]", ""))
    verify(root, "loans", "cannot establish the spatial conclusion")
    source.write_text(FINAL)
    verify(root, "loans")
    for code, reason in [
        (FINAL.replace("pair.1 = value;", "pair.0 = value;"), "contract verification failed for loans::update"),
        (FINAL.replace("final_value(pair.1)", "pair.1"), "contract verification failed for loans::update"),
        (FINAL.replace("final_value(pair.1)", "final_value(value)"), "final_value requires a borrowed field"),
        (FINAL.replace("same(value, value)", "same(final_value(pair.0), value)"),
         "final_value requires a postcondition"),
    ]:
        source.write_text(code)
        verify(root, "loans", reason)



def optional_projection(root):
    (root / "Cargo.toml").write_text(
        '[workspace]\nresolver="3"\nmembers=["borrower","writer"]\n')
    package(root, "borrower", """
#[repr(C)]
pub struct Pair<T> { pub first: T, pub rest: u64 }

#[alaya::module]
pub mod lending {
    #[logic]
    pub fn unit() -> IProp { emp() }
    #[logic]
    pub fn same(p: Int, q: Int, r: Int) -> IProp {
        empty(p == q && p == r)
    }
}

#[alaya::total]
#[alaya::spatial]
#[requires(lending::unit())]
#[ensures(lending::same(*pair, result, final_value(*pair)))]
pub fn left<T>(pair: &mut Option<Box<Pair<T>>>) -> Option<&mut T> {
    match pair {
        Some(p) => Some(&mut p.first),
        None => None,
    }
}
""")
    source = """
#[alaya::module]
pub mod cells_at {
    #[logic]
    pub fn live(at:fn(Int,Int)->IProp,p:Int,x:Int) -> IProp {
        sep(empty(0 < p), at(p,x))
    }
    #[logic]
    pub fn saved(at:fn(Int,Int)->IProp,p:Int,q:Int,v:Int,x:Int,r:Int) -> IProp {
        sep(empty(p == q && r == x), at(q,v))
    }
}
#[alaya::total]
#[alaya::spatial(old)]
#[requires(cells_at::live(cells(x.first),*x,old))]
#[ensures(cells_at::saved(cells(x.first),*x,final_value(*x),v,old,result))]
pub fn set(x: &mut Option<Box<borrower::Pair<u32>>>, v: u32) -> u32 {
    match borrower::left(x) {
        None => 0,
        Some(slot) => { let was = *slot; *slot = v; was }
    }
}
"""
    writer = package(root, "writer", source, 'borrower = { path = "../borrower" }')
    verify(root, "writer")
    client = json.loads((root / "target/alaya/clients/writer/lib.json").read_text())
    [open_client] = client["clients"]
    [slot] = open_client["slots"]
    require(slot["signature"]["result"]["kind"][2:] == ["u32", True], slot)
    require("borrower::left" not in str(client), "borrower implementation leaked into client")
    for change in [
        source.replace("*slot = v;", "*slot = was;"),
        source.replace("final_value(*x),v,old", "final_value(*x),old,old"),
        source.replace("*slot = v; was", "*slot = v; *slot"),
    ]:
        writer.write_text(change)
        verify(root, "writer", "contract verification failed for writer::set")


def buffers(root):
    (root / "Cargo.toml").write_text('[workspace]\nresolver="3"\nmembers=["buffer"]\n')
    program = """#[alaya::module]
pub mod slot {
    #[logic]
    pub fn pre(at:fn(Int, Int, Int)->IProp,p:Int,i:Int,x:Int)->IProp {
        sep(empty(0 <= i && i < 40),at(p,i,x))
    }
    #[logic]
    pub fn post(at:fn(Int, Int, Int)->IProp,p:Int,i:Int,x:Int,v:Int,r:Int)->IProp {
        sep(empty(r==x),at(p,i,v))
    }
}

#[alaya::spatial(x)]
#[requires(slot::pre(cells(p),p,i,x))]
#[ensures(slot::post(cells(p),p,i,x,v,result))]
pub unsafe fn change(p:*mut u16,i:usize,v:u16)->u16 {
    let q=p;
    unsafe { let z=*q.wrapping_add(i); *p.wrapping_add(i)=v; z }
}
"""
    source = package(root, "buffer", program)
    verify(root, "buffer")
    for case, reason in [
        (program.replace("*p.wrapping_add(i)=v;", "*p.wrapping_add(i)=z;"),
         "contract verification failed for buffer::change"),
        (program.replace("*q.wrapping_add(i)", "*q.wrapping_add(i+1)"),
         "no matching cell"),
        (program.replace("0 <= i && i < 40", "0 <= i"), "unproved bound"),
        ("pub unsafe fn escape(p:*mut u16)->*mut u16 {p.wrapping_add(1)}",
         "computed pointer must remain a local offset"),
        ("pub fn unauthorized(x:&mut u16)->u16 {let p=&raw mut *x; unsafe{*p}}",
         "raw access requires recovering an exclusive loan"),
    ]:
        source.write_text(case)
        verify(root, "buffer", reason)


def prefixes(root):
    """A new crate, different element size, no container or imported proof."""
    (root / "Cargo.toml").write_text('[workspace]\nresolver="3"\nmembers=["tail"]\n')
    program = """
#[alaya::module]
pub mod storage {
    #[logic]
    pub fn spare(a:fn(Int,Int,List<Int>)->IProp,p:Int,c:Int,i:Int,xs:List<Int>)->IProp {
        sep(empty(i == ofNat(length(xs)) && i < c && c <= 40),a(p,c,xs))
    }
    #[logic]
    pub fn changed(a:fn(Int,Int,List<Int>)->IProp,p:Int,c:Int,xs:List<Int>,z:Int)->IProp {
        a(p,c,append(xs,cons(z,nil())))
    }
}

#[alaya::spatial(xs)]
#[requires(storage::spare(buffer(p),p,c,i,xs))]
#[ensures(storage::changed(buffer(p),p,c,xs,z))]
pub unsafe fn fill(p:*mut u32,c:usize,i:usize,z:u32) {
    unsafe { p.wrapping_add(i).write(z); }
}
"""
    source = package(root, "tail", program)
    verify(root, "tail")
    for case, reason in [
        (program.replace("i < c", "i <= c"), "below capacity"),
        (program.replace("wrapping_add(i)", "wrapping_add(i+1)"),
         "contract verification failed for tail::fill"),
        (program.replace("unsafe {", "unsafe { let _old = p.wrapping_add(i).read();"),
         "requires an initialized element"),
        (program.replace("cons(z,nil())", "cons(c,nil())"),
         "contract verification failed for tail::fill"),
        (program.replace("p,c,xs,z))]", "p,i,xs,z))]"),
         "contract verification failed for tail::fill"),
        ("pub fn bad(p:*mut u16)->*mut u16 {let q=p.wrapping_add(1); q}",
         "computed pointer must remain a local offset"),
    ]:
        source.write_text(case)
        verify(root, "tail", reason)


def unwind(root):
    """The normal and exceptional exits of a call both run checked glue."""
    (root / "Cargo.toml").write_text('[workspace]\nresolver="3"\nmembers=["cleanup"]\n')
    program = """
pub struct Owner { n: usize, ptr: *mut u16, cap: usize }
#[alaya::module]
pub mod sequence {
    #[logic]
    pub fn live(a:fn(Int,Int,List<Int>)->IProp, p:Int, n:Int,xs:List<Int>) -> IProp {
        sep(empty(0 < n && n < 4611686018427387904), a(p,n,xs))
    }
    #[logic] pub fn unit() -> IProp { emp() }
    #[logic] pub fn observed(n:Int,u:Int)->IProp { empty((n == 0 && u == 1) || (0 < n && u == 0)) }
    #[logic] pub fn released() -> IProp { empty(0 == 0) }
}
impl Drop for Owner {
    #[alaya::spatial(xs)]
    #[requires(sequence::live(buffer(self.ptr),self.ptr,self.cap,xs))]
    #[ensures(sequence::released())]
    fn drop(&mut self) {
        let layout=std::alloc::Layout::array::<u16>(self.cap).unwrap();
        unsafe { std::alloc::dealloc(self.ptr.cast(),layout); }
    }
}

#[alaya::may_unwind]
#[alaya::spatial]
#[requires(sequence::unit())]
#[ensures(sequence::observed(n,unwound()))]
pub fn require_present(n:usize){assert!(n>0);}
#[alaya::may_unwind]
#[alaya::spatial(xs)]
#[requires(sequence::live(buffer(b.ptr),b.ptr,b.cap,xs))]
#[ensures(sequence::observed(b.n,unwound()))]
pub fn discard_checked(b:Owner){ require_present(b.n); }
"""
    source = package(root, "cleanup", program)
    scalar = """
#[alaya::module]
pub mod outcomes {
    #[logic] pub fn unit() -> IProp { emp() }
    #[logic] pub fn length(n:Int, flag:Int, value:Int) -> IProp {
        empty((n == 0 && flag == 1 && value == 0) || (0 < n && flag == 0 && value == n))
    }
}
#[alaya::may_unwind]
#[alaya::total]
#[alaya::spatial]
#[requires(outcomes::unit())]
#[ensures(outcomes::length(n, unwound(), result_or_zero()))]
pub fn check(n:usize) -> usize { assert!(n>0); n }
#[alaya::may_unwind]
#[alaya::total]
#[alaya::spatial]
#[requires(outcomes::unit())]
#[ensures(outcomes::length(n, unwound(), result_or_zero()))]
pub fn choose(n:usize) -> usize { check(n) }
"""
    source.write_text(scalar)
    verify(root, "cleanup")
    aggregate = """
#[alaya::module]
pub mod outcomes {
    #[logic] pub fn unit() -> IProp { emp() }
    #[logic] pub fn both(n:Int, flag:Int, a:Int, b:Int) -> IProp {
        empty((n == 0 && flag == 1 && a == 0 && b == 0) ||
              (0 < n && flag == 0 && a == n && b == 42))
    }
}
#[alaya::may_unwind]
#[alaya::total]
#[alaya::spatial]
#[requires(outcomes::unit())]
#[ensures(outcomes::both(n,unwound(),result_or_zero(result.0),result_or_zero(result.1)))]
pub fn check(n:u16) -> (u16,u8) { assert!(n>0); (n,42) }
#[alaya::may_unwind]
#[alaya::total]
#[alaya::spatial]
#[requires(outcomes::unit())]
#[ensures(outcomes::both(n,unwound(),result_or_zero(result.0),result_or_zero(result.1)))]
pub fn choose(n:u16) -> (u16,u8) { check(n) }
"""
    source.write_text(aggregate)
    verify(root, "cleanup")
    source.write_text(program)
    verify(root, "cleanup")
    source.write_text(program.replace("#[alaya::may_unwind]", "#[alaya::total] #[alaya::may_unwind]"))
    verify(root, "cleanup")
    for check in ['if n == 0 { panic!() }', 'if n == 0 { panic!("empty") }',
                  'assert!(n > 0, "length must be positive");']:
        source.write_text(program.replace("assert!(n>0);", check))
        verify(root, "cleanup")
    for case, reason in [
        ('pub fn check() { panic!("error"); }', "contract verification failed"),
        ('#[alaya::may_unwind] pub fn check(n:usize) { panic!("value {n}"); }',
         "dynamic formatting on unwind paths is unsupported"),
        (program.replace("n == 0 && u == 1", "n == 0 && u == 0"),
         "contract verification failed for cleanup::require_present"),
        (program.replace("require_present(b.n);", "require_present(1);"),
         "contract verification failed for cleanup::discard_checked"),
        # The return path restores the original capacity. Only unwinding
        # from require_present can expose the bad layout to Drop.
        (program.replace("discard_checked(b:", "discard_checked(mut b:")
            .replace("require_present(b.n);",
                "let cap = b.cap; b.cap = 0; require_present(b.n); b.cap = cap;"),
         "contract verification failed for cleanup::discard_checked"),
        (program.replace("#[alaya::may_unwind]", "", 1), "unwound() requires"),
        (program.replace("#[alaya::may_unwind]\n#[alaya::spatial(xs)]", "#[alaya::spatial(xs)]")
            .replace("sequence::observed(b.n,unwound())", "sequence::released()"),
         "caller cannot discard an unwind outcome"),
        ("pub fn check(n:usize) { assert!(n>0) }", "contract verification failed"),
        (aggregate.replace("result_or_zero(result.1)", "result.1", 1),
         "use result_or_zero(result.field)"),
        (aggregate.replace("result_or_zero(result.1)", "result_or_zero(result.0)", 1),
         "contract verification failed for cleanup::check"),
        (aggregate.replace("result_or_zero(result.1)", "result_or_zero(n)", 1),
         "result_or_zero expects one scalar field"),
        (aggregate.replace("result_or_zero(result.1)", "result_or_zero()", 1),
         "result_or_zero() requires a scalar"),
        (scalar.replace("result_or_zero()", "result", 1), "use result_or_zero()"),
        (scalar.replace("value == 0", "value == 1"), "contract verification failed for cleanup::check"),
        (scalar.replace("check(n) }", "check(1) }"), "contract verification failed for cleanup::choose"),
        (program.replace("observed(n,unwound())", "observed(n,result_or_zero())"),
         "result_or_zero() requires a scalar"),
    ]:
        source.write_text(case)
        verify(root, "cleanup", reason)


def destructors(root):
    """MIR retains implicit drops after moves and on only one branch."""
    (root / "Cargo.toml").write_text('[workspace]\nresolver="3"\nmembers=["owner"]\n')
    base = """
pub struct Owner { ptr: *mut u16, cap: usize }
#[alaya::module]
pub mod sequence {
    #[logic]
    pub fn live(a:fn(Int,Int,List<Int>)->IProp, p:Int, n:Int,xs:List<Int>) -> IProp {
        sep(empty(0 < n && n < 4611686018427387904), a(p,n,xs))
    }
    #[logic]
    pub fn both(a:fn(Int,Int,List<Int>)->IProp,p:Int,c:Int,xs:List<Int>,
                b:fn(Int,Int,List<Int>)->IProp,q:Int,d:Int,ys:List<Int>) -> IProp {
        sep(live(a,p,c,xs),live(b,q,d,ys))
    }
    #[logic] pub fn released() -> IProp { empty(0 == 0) }
}
impl Drop for Owner {
    #[alaya::spatial(xs)]
    #[requires(sequence::live(buffer(self.ptr),self.ptr,self.cap,xs))]
    #[ensures(sequence::released())]
    fn drop(&mut self) {
        let layout=std::alloc::Layout::array::<u16>(self.cap).unwrap();
        unsafe { std::alloc::dealloc(self.ptr.cast(),layout); }
    }
}
"""
    program = base + """
#[alaya::spatial(xs)]
#[requires(sequence::live(buffer(b.ptr),b.ptr,b.cap,xs))]
#[ensures(sequence::released())]
pub fn destroy(b:Owner) { drop(b) }
#[alaya::spatial(xs)]
#[requires(sequence::live(buffer(b.ptr),b.ptr,b.cap,xs))]
#[ensures(sequence::released())]
pub fn leave(b:Owner) { let _n = b.cap; }
#[alaya::spatial(xs)]
#[requires(sequence::live(buffer(b.ptr),b.ptr,b.cap,xs))]
#[ensures(sequence::released())]
pub fn choose(b:Owner,x:bool) {
    if x { let t = b; drop(t); }
}
"""
    source = package(root, "owner", program)
    verify(root, "owner")
    free = "std::alloc::dealloc(self.ptr.cast(),layout);"
    for case, reason in [
        (program.replace(free, ""), "contract verification failed"),
        (program.replace(free, free + free), "contract verification failed"),
        (program.replace("(self.cap).unwrap()", "(1).unwrap()"), "contract verification failed"),
        (program.replace("let _n = b.cap;", "let mut t = b; t.cap = 1;"),
         "contract verification failed for owner::leave"),
        (program.replace("let t = b; drop(t);", "let mut t = b; t.cap = 0; drop(t);"),
         "contract verification failed for owner::choose"),
    ]:
        source.write_text(case)
        verify(root, "owner", reason)

    # In each branch only the field left in place should run implicit glue.
    wrapped = base + """
pub struct Tail { pub second: Owner, pub flag: bool }
pub struct Pair { pub first: Owner, pub rest: Tail }
#[alaya::spatial(xs,ys)]
#[requires(sequence::both(buffer(pair.first.ptr),pair.first.ptr,pair.first.cap,xs,
                          buffer(pair.rest.second.ptr),pair.rest.second.ptr,pair.rest.second.cap,ys))]
#[ensures(sequence::released())]
pub fn leave(pair:Pair) {let _flag=pair.rest.flag;}

#[alaya::spatial(xs,ys)]
#[requires(sequence::both(buffer(pair.first.ptr),pair.first.ptr,pair.first.cap,xs,
                          buffer(pair.rest.second.ptr),pair.rest.second.ptr,pair.rest.second.cap,ys))]
#[ensures(sequence::released())]
pub fn split(pair:Pair) {
    if pair.rest.flag { drop(pair.rest.second); }
    else { let left=pair.first;drop(left); }
}
"""
    source.write_text(wrapped)
    verify(root, "owner")
    for path in ["pair.first.cap", "pair.rest.second.cap"]:
        source.write_text(wrapped.replace("pub fn split(pair:", "pub fn split(mut pair:")
            .replace("if pair.rest.flag", f"{path}=0; if pair.rest.flag"))
        verify(root, "owner", "contract verification failed for owner::split")


def element_loans(root):
    """Forming the reference needs initialized bytes, even before use."""
    (root / "Cargo.toml").write_text('[workspace]\nresolver="3"\nmembers=["lending"]\n')
    program = """
pub struct Storage { ptr:*mut u32, len:usize, cap:usize }

#[alaya::module]
pub mod view {
    #[logic]
    pub fn stored(a:fn(Int,Int,List<Int>)->IProp,p:Int,n:Int,c:Int,xs:List<Int>) -> IProp {
        sep(empty(n == ofNat(length(xs)) && n <= c && c < 2305843009213693952), a(p,c,xs))
    }
    #[logic]
    pub fn item(a:fn(Int,Int,List<Int>)->IProp,p:Int,n:Int,c:Int,i:Int,r:Int,xs:List<Int>) -> IProp {
        sep(empty((i < n && 0 < r && r == p + i * 4) || (n <= i && r == 0)), a(p,c,xs))
    }
}

#[alaya::spatial(xs)]
#[requires(view::stored(buffer(a.ptr),a.ptr,a.len,a.cap,xs))]
#[ensures(view::item(buffer(a.ptr),a.ptr,a.len,a.cap,index,result,xs))]
pub fn fetch(a:&mut Storage,index:usize) -> Option<&mut u32> {
    if index >= a.len { None } else { Some(unsafe { &mut *a.ptr.wrapping_add(index) }) }
}
"""
    source = package(root, "lending", program)
    verify(root, "lending")
    for case, reason in [
        (program.replace("index >= a.len", "index >= a.cap"), "requires an initialized element"),
        (program.replace("index >= a.len", "index > a.len"), "requires an initialized element"),
        (program.replace("n == ofNat", "n >= ofNat"), "requires an initialized element"),
        (program.replace("i * 4", "i * 2"), "contract verification failed"),
        (program.replace("r == 0", "r == p"), "contract verification failed"),
    ]:
        source.write_text(case)
        verify(root, "lending", reason)


def interior(root):
    """Recover the original allocation through a checked interior address."""
    (root / "Cargo.toml").write_text('[workspace]\nresolver="3"\nmembers=["inside"]\n')
    program = """
#[alaya::module]
pub mod storage {
 #[logic]
 pub fn at(a:fn(Int,Int,List<Int>)->IProp,p:Int,q:Int,c:Int,xs:List<Int>,x:Int,ys:List<Int>) -> IProp {
    sep(empty(q == p + ofNat(length(xs)) * 4 && ofNat(length(xs)) < c), a(p,c,append(xs,cons(x,ys))))
 }
 #[logic]
 pub fn put(a:fn(Int,Int,List<Int>)->IProp,p:Int,c:Int,xs:List<Int>,x:Int,z:Int,ys:List<Int>,r:Int) -> IProp {
    sep(empty(x == r),a(p,c,append(xs,cons(z,ys))))
 }
}

#[alaya::spatial(xs,x,ys)]
#[requires(storage::at(buffer(p),p,q,c,xs,x,ys))]
#[ensures(storage::put(buffer(p),p,c,xs,x,z,ys,result))]
pub unsafe fn change(p:*mut u32,q:*mut u32,c:usize,z:u32)->u32{
 unsafe { let old = *q; *q = z; old }
}
"""
    source = package(root, "inside", program)
    verify(root, "inside")
    for case in [
        program.replace("* 4", "* 2"),
        program.replace("q == p +", "q == p + 4 +"),
        program.replace("q == p +", "q == 0 +"),
        program.replace("cons(z,ys)", "cons(x,ys)"),
        program.replace("cons(z,ys)", "cons(z,nil())"),
    ]:
        source.write_text(case)
        verify(root, "inside", "contract verification failed for inside::change")


def copying(root):
    """The count follows the source initialization and the destination layout."""
    (root / "Cargo.toml").write_text('[workspace]\nresolver="3"\nmembers=["transfer"]\n')
    program = """
#[alaya::module]
pub mod model {
    #[logic]
    pub fn before(a:fn(Int,Int,List<Int>)->IProp,p:Int,q:Int,c:Int,d:Int,n:Int,xs:List<Int>)->IProp {
        sep(empty(n == ofNat(length(xs)) && n <= d),
            sep(a(p,c,xs),a(q,d,nil())))
    }
    #[logic]
    pub fn after(a:fn(Int,Int,List<Int>)->IProp,p:Int,q:Int,c:Int,d:Int,xs:List<Int>)->IProp {
        sep(a(p,c,xs),a(q,d,xs))
    }
}

#[alaya::spatial(xs)]
#[requires(model::before(buffer(p),p,q,c,d,n,xs))]
#[ensures(model::after(buffer(p),p,q,c,d,xs))]
pub unsafe fn transfer(p:*mut u32,q:*mut u32,c:usize,d:usize,n:usize) {
    unsafe { std::ptr::copy_nonoverlapping(p,q,n); }
}
"""
    source = package(root, "transfer", program)
    verify(root, "transfer")
    for case, reason in [
        (program.replace("n <= d", "n <= c"), "exceed the destination capacity"),
        (program.replace("n == ofNat", "n >= ofNat"), "must match the initialized prefix"),
        (program.replace("nonoverlapping(p,q", "nonoverlapping(p,p"), "empty destination"),
        (program.replace("a(q,d,xs)", "a(q,d,nil())"), "contract verification failed"),
        (program.replace("a(q,d,nil())", "a(q,d,xs)"), "empty destination"),
    ]:
        source.write_text(case)
        verify(root, "transfer", reason)


def allocations(root):
    """A dynamically sized u32 allocation needs its matching ticket and layout."""
    (root / "Cargo.toml").write_text('[workspace]\nresolver="3"\nmembers=["heap"]\n')
    program = """
#[alaya::module]
pub mod storage {
    #[logic]
    pub fn fits(n:Int) -> IProp { empty(0 < n && n < 2305843009213693952) }
    #[logic]
    pub fn fresh(a:fn(Int,Int,List<Int>)->IProp, p:Int, n:Int) -> IProp {
        sep(empty(0 < p), a(p,n,nil()))
    }
    #[logic]
    pub fn live(a:fn(Int,Int,List<Int>)->IProp, p:Int, n:Int,xs:List<Int>) -> IProp {
        sep(empty(0 < n && n < 2305843009213693952), a(p,n,xs))
    }
    #[logic]
    pub fn done() -> IProp { empty(0 == 0) }
}

#[alaya::spatial]
#[requires(storage::fits(n))]
#[ensures(storage::fresh(buffer(result),result,n))]
pub fn allocate(n:usize)->*mut u32 {
 let layout=std::alloc::Layout::array::<u32>(n).unwrap();
 let p = unsafe { std::alloc::alloc(layout).cast::<u32>() };
 assert!(!p.is_null());
 p
}

#[alaya::spatial(xs)]
#[requires(storage::live(buffer(p),p,n,xs))]
#[ensures(storage::done())]
pub unsafe fn clear(p:*mut u32,n:usize) {
 let layout=std::alloc::Layout::array::<u32>(n).unwrap();
 unsafe { std::alloc::dealloc(p.cast(),layout) }
}

"""
    source = package(root, "heap", program)
    verify(root, "heap")
    free = "unsafe { std::alloc::dealloc(p.cast(),layout) }"
    missing = "deallocation requires the whole buffer"
    alloc = "contract verification failed for heap::allocate"
    for case, reason in [
        (program.replace("0 < n", "0 <= n", 1), alloc),
        (program.replace("!p.is_null()", "p.is_null()"), alloc),
        (program.replace("n < 2305843009213693952", "n <= 2305843009213693952", 1), alloc),
        (program.replace(free, free + " " + free), missing),
        (program.replace(free, "let layout=std::alloc::Layout::array::<u32>(n-1).unwrap(); " + free),
         missing),
        (program.replace(free, "let layout=std::alloc::Layout::array::<u16>(n).unwrap(); " + free),
         missing),
    ]:
        source.write_text(case)
        verify(root, "heap", reason)

    twice = """
#[alaya::total]
#[alaya::spatial]
#[requires(storage::fits(n))]
#[ensures(storage::done())]
pub fn pair(n:usize) {
    let a = allocate(n);
    let b = allocate(n);
    unsafe { clear(a,n); clear(b,n) }
}
"""
    # A proved runtime cap gives a composable effect. An
    # unused comparison cannot be used to justify that cap.
    bounded = program.replace("n < 2305843009213693952", "n <= 65536")
    source.write_text(bounded.replace(" let layout=", " assert!(n <= 65536); let layout=", 1)
                      + twice)
    verify(root, "heap")
    source.write_text(program.replace(" let layout=", " let _unrelated = n <= 65536; let layout=", 1)
                      + twice)
    verify(root, "heap", "heap reservation exceeds the address space")


def equalities(root):
    """Two ghosts are fixed by a chain of equations outside the footprint."""
    (root / "Cargo.toml").write_text('[workspace]\nresolver="3"\nmembers=["equations"]\n')
    program = """
#[alaya::module]
pub mod relation {
    #[logic]
    pub fn agrees(x:Int,a:Int,b:Int) -> IProp {
        empty(a == b && b == x)
    }
    #[logic]
    pub fn output(z:Int,a:Int) -> IProp { empty(z == a) }
    #[logic]
    pub fn same(x:Int) -> IProp { empty(x == x) }
}
#[alaya::spatial(a,b)]
#[requires(relation::agrees(x,a,b))]
#[ensures(relation::output(result,a))]
pub fn duplicate(x:u16) -> u16 { x }
#[alaya::spatial]
#[requires(relation::same(x))]
#[ensures(relation::output(result,x))]
pub fn invoke(x:u16) -> u16 { duplicate(x) }
"""
    source = package(root, "equations", program)
    verify(root, "equations")
    # Guessing a witness never discharges the side conditions.
    source.write_text(program.replace("b == x", "b == x && a == 0"))
    verify(root, "equations", "contract verification failed for equations::invoke")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        shared_slices(Path(tmp))
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        unwind(Path(tmp))
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        destructors(Path(tmp))
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        element_loans(Path(tmp))
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        interior(Path(tmp))
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        copying(Path(tmp))
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        allocations(Path(tmp))
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        prefixes(Path(tmp))
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        buffers(Path(tmp))
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        equalities(Path(tmp))
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        optional_projection(Path(tmp))
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        final_fields(Path(tmp))
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        downstream(Path(tmp))
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        abstract_operations(Path(tmp))
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        projections(Path(tmp))
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        choices(Path(tmp))
    print("Checked ghost projection, separate spatial clients, framed calls, stale slots and incorrect updates.")
