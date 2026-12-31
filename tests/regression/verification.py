"""End-to-end controls for indexed MIR, default coverage, permissions and proof sites."""
from copy import deepcopy
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from tests.support.replay import ROOT, CHECK, require, run


def driver(root, text, *args, reject=None):
    (root / "src/lib.rs").write_text(text)
    env = dict(os.environ, CARGO_NET_OFFLINE="true",
               CARGO_TARGET_DIR=str(ROOT / "target/svr-controls"))
    for key in ("DYLD_LIBRARY_PATH", "LD_LIBRARY_PATH"):
        env.pop(key, None)
    proc = subprocess.run([ROOT / "target/debug/cargo-alaya", *args],
                          cwd=root, env=env, text=True, capture_output=True, timeout=300)
    if reject:
        require(proc.returncode == 101 and reject in proc.stderr, (reject, proc.stderr[-1600:]))
        print("Rejected", reject, flush=True)
    else:
        require(proc.returncode == 0, (proc.stderr[-1800:], proc.stdout[-500:]))
    return proc


def check_client_replay(root):
    """Use the ordinary public driver without any client list or Lean project."""
    source = """
#[alaya::ensures(result == x)]
pub fn deliver(x: u8) -> u8 { x }

#[alaya::ensures(result == x)]
pub fn forward(x: u8) -> u8 { deliver(x) }
"""
    label = "consumer::forward"
    out = ROOT / "target/svr-controls/alaya"
    manifest = out / "clients/consumer/lib.json"
    cache = manifest.with_suffix(".proofs.json")
    program = out / "contracts/consumer/lib.json"
    strict = ("--lib", "--deny-unverified", "--message-format=json")

    def replayed(text, cmd="build"):
        checked = driver(root, text, cmd, *strict)
        events = list(map(json.loads, checked.stdout.splitlines()))
        require({e["name"] for e in events if e["reason"] == "svr-function" and
                 e["status"] == "Verified"} >= {label}, events[-3:])
        return [e["name"] for e in events if e["reason"] == "svr-client-replay"]

    def snapshot():
        return [(f.read_bytes(), f.stat().st_mtime_ns) for f in (manifest, cache)]

    def bindings():
        [client] = [f for f in json.loads(program.read_bytes())["functions"] if f["name"] == label]
        require(client["imports"] == client["evidence"]["imports"], "wrong compiler binding")
        return client["imports"]

    # Exercise the optional Lean interface separately. It must transport
    # the exact compiled theorem, never fall back to re-solving a changed
    # client, even when the new program independently passes Cargo.
    def compile_interface():
        (root / "clients.json").write_bytes(manifest.read_bytes())
        src = root / "Frozen.lean"
        src.write_text("""import Svr.Verification.Clients
namespace Frozen
set_option maxHeartbeats 10000000
#svr_clients "clients.json"
end Frozen
""")
        run("lake", "env", "lean", "-R", root, "-o", root / "Frozen.olean", src)
        (root / "Against.lean").write_text("""import Svr.Verification.Check
import Frozen
namespace Against
set_option maxHeartbeats 10000000
#svr_link "current.json" using Frozen
end Against
""")

    def link(reason=None):
        (root / "current.json").write_bytes(program.read_bytes())
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(
            [str(root), os.environ.get("LEAN_PATH", "")]).rstrip(os.pathsep))
        run("lake", "env", "lean", root / "Against.lean", env=env, reject=reason)

    replayed(source)
    before, original = snapshot(), bindings()
    clients = json.loads(manifest.read_bytes())["clients"]
    require([c["name"] for c in clients] == [label], "missed generated clients")
    saved = json.loads(cache.read_bytes())
    require(list(saved) == [label] and saved[label]["proof"], "missing proof candidate")
    compile_interface()
    # Replace the provider with a different implementation and a different rustc ID.
    other = source.replace("deliver", "supply").replace("{ x }", "{ x + 0 }")
    require(replayed(other) == [label], "did not reuse the client proof")
    require(before == snapshot() and original != bindings(), "public slots depend on rustc IDs")
    link()
    require(replayed(other, "check") == [label] and before == snapshot(), "check wrote a new proof")
    for forged in ([["c", ["True", "intro"], []]], [["generated", 999]], [["wp", 0]], [["ref", 0]]):
        bad = deepcopy(saved)
        bad[label]["proof"] = forged
        cache.write_text(json.dumps(bad))
        require(not replayed(other), "trusted an invalid client proof")
        require(json.loads(cache.read_bytes()) == saved, "failed to repair a bad candidate")
    stale = deepcopy(saved)
    require(stale[label]["key"]["signature"].pop("format") == "svr/program/28", "unversioned proof")
    cache.write_text(json.dumps(stale))
    require(not replayed(other), "reused a proof from the previous observation layout")
    require(json.loads(cache.read_bytes()) == saved, "stale observation layout persisted")
    changed_facts = deepcopy(saved)
    source_key = changed_facts[label]["key"]["source"]
    require(source_key == {k: clients[0][k] for k in ("body", "loans", "proofs", "decreases")},
            "incomplete replay source")
    require(source_key["decreases"] is None, "invented an explicit measure")
    ranked = deepcopy(saved)
    ranked[label]["key"]["source"]["decreases"] = ["slot", 0]
    cache.write_text(json.dumps(ranked))
    require(not replayed(other), "reused a candidate with a different entry rank")
    require(json.loads(cache.read_bytes()) == saved, "stale entry rank persisted")
    source_key["loans"].append({"id": 0, "region": 1, "issued": [0, 0], "activation": None, "ends": []})
    cache.write_text(json.dumps(changed_facts))
    require(not replayed(other), "reused a candidate with a different loan schedule")
    require(json.loads(cache.read_bytes()) == saved, "stale loan schedule persisted")
    # No amount of cached evidence can turn an invalid implementation, a
    # weaker public guarantee or an explicit proof hole into a certificate.
    before = snapshot()
    for broken, reason in [
        (other.replace("x + 0", "0"), "contract verification failed for consumer::supply"),
        (other.replace("result == x", "result <= x", 1), "contract verification failed for " + label),
        (other.replace("{ supply(x)", "{ alaya::proof! { _ } supply(x)"), "has an open VC"),
    ]:
        driver(root, broken, "build", *strict, reject=reason)
        require(before == snapshot(), "failed verification changed the client artifacts")
    # The public observations agree, but a safe diverging provider can
    # no longer justify the old client's totality theorem.
    weaker = other.replace("{ x + 0 }", "{ loop {} }")
    require(not replayed(weaker), "reused TWP after provider lost termination")
    link("compiled client contract, proof imports or public slots changed")
    partial = json.loads(program.read_bytes())["functions"]
    require(all(f["evidence"]["public"]["correctness"] == "partial" for f in partial), partial)
    driver(root, weaker.replace("pub fn forward", "#[alaya::total] pub fn forward"),
           "check", *strict, reject="total correctness required")
    require(not replayed(other), "reused a stale partial slot for a total implementation")
    link()
    changed = other.replace("supply(x) }", "supply(x) + 0 }")
    require(not replayed(changed), "reused a proof of another CFG")
    link("sameSource")
    changed = changed.replace("result == x", "result == x && result <= 255", 1)
    require(not replayed(changed), "reused a proof for another slot contract")
    link("compiled client contract, proof imports or public slots changed")
    require(replayed(changed) == [label], "could not reuse fresh proof data")
    print("Checked ordinary Cargo client proof reuse, rebinding, invalidation and repair", flush=True)


def modes(proc):
    return {m["name"].removeprefix("consumer::"): (m["requested"], m["established"])
            for m in map(json.loads, proc.stdout.splitlines()) if m["reason"] == "svr-function"}


def check_modes(root):
    strict = ("--lib", "--deny-unverified")
    ok = """
pub fn spin() { loop {} }
pub fn follow() { spin(); }
pub fn hold_forever(x: &mut i32) { loop { *x = 0; } }
pub fn listen(x: &mut u8) -> ! { loop { *x = 0; } }
pub fn delegate(x: &mut u8) -> ! { listen(x) }
#[alaya::ensures(result > 0)]
pub fn nonzero(x: &mut u8, n: u8) -> u8 { if n == 0 { delegate(x) } n }
#[alaya::total]
#[alaya::ensures(result == n)]
pub fn count(n: u8) -> u8 {
    let mut i = 0u8;
    #[invariant(i <= n)]
    while i < n { i += 1; }
    i
}
pub fn inferred(n: u8) -> u8 { count(n) }
#[alaya::requires(n > 0)]
#[alaya::ensures(result == n)]
#[alaya::total]
pub fn skip(n: u8) -> u8 { if n == 0 { spin() } n }
#[alaya::requires(n > 0)]
pub fn skip_loop(n: u8) -> u8 { if n == 0 { loop {} } n }
#[alaya::requires(n > 0)]
pub fn skip_call(n: u8) -> u8 { if n == 0 { spin() } n }
"""
    proc = driver(root, ok, "build", *strict, "--message-format=json")
    got = modes(proc)
    require(got == {"spin": ("partial", "partial"), "follow": ("partial", "partial"),
                    "listen": ("partial", "partial"), "delegate": ("partial", "partial"),
                    "nonzero": ("partial", "partial"),
                    "hold_forever": ("partial", "partial"), "count": ("total", "total"),
                    "inferred": ("partial", "total"), "skip": ("total", "total"),
                    "skip_loop": ("partial", "total"), "skip_call": ("partial", "total")}, got)
    data = json.loads((ROOT / "target/svr-controls/alaya/contracts/consumer/lib.json").read_bytes())
    for mutate_field in ["requested", "public"]:
        forged = deepcopy(data)
        cert = next(f for f in forged["functions"] if f["name"] == "consumer::spin")["evidence"]
        if mutate_field == "public":
            cert["public"]["correctness"] = "total"
        else:
            cert["requested"] = "total"
        replay(root, forged, "stale or altered CFG plan")
    for text, why in [
        ("#[alaya::total] pub fn spin(){loop{}}", "cannot establish termination"),
        ("pub fn spin(){loop{}} #[alaya::total] pub fn call(){spin()}", "only partial correctness"),
        ("pub fn spin()->!{loop{}} #[alaya::total] pub fn call()->u8{spin()}", "only partial correctness"),
        ("#[alaya::requires(k > 0)] pub fn spin(k:u8)->!{loop{}} pub fn call(){spin(0)}", "consumer::call"),
        ("pub fn crash()->!{assert!(false);loop{}} pub fn call(){crash()}", "consumer::crash"),
        ("pub fn spin()->!{loop{}} #[alaya::ensures(result>0)] pub fn call(x:bool)->u8{if x {spin()} 0}", "consumer::call"),
        ("#[alaya::requires(true)] pub fn bad(){#[decreases(1)] loop{}}", "consumer::bad"),
        ("#[alaya::ensures(result==0)] pub fn bad(n:u8)->u8{if n==0{loop{}} n}", "consumer::bad"),
        ("#[alaya::total] #[alaya::total] pub fn bad(){}", "duplicate total requirement"),
    ]:
        driver(root, text, "check", *strict, reject=why)
    for attr in ["", "#[alaya::total]"]:
        driver(root, attr + "pub fn fail(x:u8){loop{assert!(x==1);}}",
               "check", *strict, reject="contract verification failed for consumer::fail")
        driver(root, attr + "pub fn overflow(x:u8)->u8{let mut i=x;loop{i+=1;}}",
               "check", *strict, reject="contract verification failed for consumer::overflow")
    print("Checked default WP, explicit and inferred TWP, calls and receipt rejection", flush=True)


def check_arrays(root):
    """Check field strides, cloned reservations and bounded contract observations."""
    source = """
#[alaya::requires(i < data.len())]
#[alaya::ensures(refers_to(result, data[i]))]
#[alaya::ensures(*data == old(*data))]
pub fn element(data: &mut [u16; 3], i: usize) -> &mut u16 { &mut data[i] }
#[alaya::ensures(i >= a.len() || result == a[i])]
pub fn read(a: &[u16; 3], i: usize) -> u16 { if i < a.len() { a[i] } else { 0 } }
#[alaya::ensures(result == a[1])]
pub fn middle(a: [bool; 3]) -> bool { let [_, x, _] = a; x }
pub fn empty(x: u8) -> [u8; 0] { [x; 0] }
#[alaya::ensures(result == data.is_empty())]
pub fn is_empty(data: &mut [i32]) -> bool { data.is_empty() }
#[alaya::ensures(result[0] == b && result[1] == a)]
pub fn build(a: u8, b: u8) -> [u8; 2] {
    let mut xs = [a; 2];
    xs[0] = b;
    alaya::proof! { let h: proof!(xs[0] == b) = auto(); auto() }
    xs
}
"""
    strict = ("--lib", "--deny-unverified", "--no-search")
    driver(root, source, "build", *strict)
    path = ROOT / "target/svr-controls/alaya/contracts/consumer/lib.json"
    original = json.loads(path.read_bytes())
    elem = next(f for f in original["functions"] if f["name"] == "consumer::element")
    original["functions"] = [elem]
    array = elem["body"]["signature"]["parameters"][0]["kind"][1]
    require(array["kind"][0] == "array" and array["kind"][2] == [0, 2, 4], array)
    blocks = elem["body"]["blocks"]
    table = next(b["terminator"][2] for b in blocks if b["terminator"][0] == "switch")
    sites = [[n, 0] for _, n in table]
    arms = [l for l in elem["loans"] if l["issued"] in sites]
    require(len(arms) == 3 and len({l["region"] for l in arms}) == 1, arms)
    broken = deepcopy(original)
    broken["functions"][0]["body"]["signature"]["parameters"][0]["kind"][1]["kind"][2][1] = 1
    replay(root, broken, "invalid array element layout")
    broken = deepcopy(original)
    broken["functions"][0]["loans"].remove(arms[-1])
    replay(root, broken, "borrow without compiler loan")
    broken = deepcopy(original)
    choice = broken["functions"][0]["body"]["blocks"][sites[-1][0]]["statements"][0]
    require(choice[0] == "borrow", choice)
    choice[2]["projection"][-1] = {"field": 0}
    replay(root, broken, "contract verification failed for consumer::element")

    driver(root, "pub fn excessive(a: &[u8; 1025]) {}", "build", *strict,
           reject="fixed array exceeds the 1024-field expansion budget")
    for bad in [
        "pub fn bad(a: &[u16; 2], i: usize) -> u16 { a[i] }",
        "#[alaya::ensures(!(a[i] != a[i]))] pub fn bad(a: &[u8; 2], i: usize) {}",
        "#[alaya::ensures(a[i] == a[i] || i >= 2)] pub fn bad(a: &[u8; 2], i: usize) {}",
        "#[alaya::requires(i < 2)] #[alaya::ensures(a[i] == v)] "
        "pub fn bad(a: &mut [u16; 2], i: usize, v: u16) { a[0] = v; }",
    ]:
        driver(root, bad, "build", *strict, reject="contract verification failed for consumer::bad")


def check_shared(root):
    strict = ("--lib", "--deny-unverified")
    source = """
#[alaya::ensures(result == *x)]
pub fn peek(x: &u8) -> u8 { *x }
#[alaya::ensures(result == old(*x) && *x == 42)]
pub fn write(x: &mut u8) -> u8 {
    let a = &*x;
    let b = a;
    let result = peek(b);
    *x = 42;
    result
}
pub fn choose(x:&u8, take:bool) -> u8 {
    let y = x;
    if take { *y } else { 0 }
}
#[alaya::total]
pub fn repeated(x:&u8, n:u8) {
    let mut i = 0;
    #[invariant(i <= n)]
    while i < n { let y = x; let _z = *y; i += 1; }
}
"""
    driver(root, source, "build", *strict)
    path = ROOT / "target/svr-controls/alaya/contracts/consumer/lib.json"
    data = json.loads(path.read_bytes())

    def select(name):
        d = deepcopy(data)
        return d, next(f for f in d["functions"] if f["name"] == "consumer::" + name)

    d, f = select("peek")
    f["body"]["blocks"][0]["statements"].append(
        ["assign", {"local": 1, "projection": ["deref"]}, [["int", "0"]]])
    replay(root, d, "exclusive access through a shared reference")
    d, f = select("write")
    parent = next(l for l in f["loans"] if l["region"] is not None)
    parent["region"] = None
    replay(root, d, "only shared references can inherit a loan")
    d, f = select("write")
    copies = [l for l in f["loans"] if l["region"] is None]
    require(len(copies) >= 2, copies)
    copies[0]["ends"] = []
    replay(root, d, "return with a live child")
    d, f = select("write")
    call = f["body"]["blocks"][0]["terminator"]
    require(call[0] == "call" and call[2][0][0] == "shared", call)
    call[2][0][0] = "mut"
    replay(root, d, "loan kind differs from signature")
    driver(root, source.replace("result == *x", "result != *x"), "check", *strict,
           reject="contract verification failed for consumer::peek")


def check_atomics(root):
    strict = ("--lib", "--deny-unverified", "--no-search")
    source = """
use std::sync::atomic::{AtomicU16, Ordering};
#[alaya::ensures(a.model() == x.model())]
pub fn save(a: &AtomicU16, x: u16) {
    a.store(x, Ordering::SeqCst);
}
#[alaya::ensures(a.model() == old(a.model()) && result.model() == a.model())]
pub fn get(a: &AtomicU16) -> u16 { a.load(Ordering::SeqCst) }
#[alaya::ensures(result.model() == old(a.model()))]
#[alaya::ensures(a.model() == result.model() + x.model() ||
                 a.model() == result.model() + x.model() - 65536)]
pub fn bump(a: &AtomicU16, x: u16) -> u16 { a.fetch_add(x, Ordering::SeqCst) }
pub fn peek(x: &u16) -> u16 { *x }
"""
    driver(root, source, "build", *strict)
    path = ROOT / "target/svr-controls/alaya/contracts/consumer/lib.json"
    data = json.loads(path.read_bytes())

    def entry(name):
        d = deepcopy(data)
        f = next(f for f in d["functions"] if f["name"] == "consumer::" + name)
        return d, f["body"]["blocks"][0]

    d, b = entry("get")
    op, h, dest, target = b["terminator"]
    require(op == "atomic_load", op)
    b["statements"].append(["assign", dest, [["read", {"local": h, "projection": ["deref"]}]]])
    b["terminator"] = ["goto", target]
    replay(root, d, "ordinary access to an atomic field")
    d, b = entry("peek")
    b["terminator"] = ["atomic_store", 1, ["int", "0"], 0]
    replay(root, d, "expected a shared atomic integer")
    d, b = entry("save")
    require(b["terminator"][0] == "atomic_store", b)
    b["terminator"][2] = ["int", "0"]
    replay(root, d, "contract verification failed for consumer::save")
    d, b = entry("bump")
    require(b["terminator"][:2] == ["atomic_rmw", "add"], b)
    b["terminator"][1] = "sub"
    replay(root, d, "contract verification failed for consumer::bump")
    d, b = entry("bump")
    b["terminator"][4] = {"local": 1, "projection": ["deref"]}
    replay(root, d, "ordinary access to an atomic field")
    driver(root, source.replace("result.model() == old(a.model())", "result.model() == a.model()"),
           "check", *strict, reject="contract verification failed for consumer::bump")
    driver(root, source.replace("Ordering::SeqCst", "Ordering::Relaxed"),
           "check", *strict, reject="expected literal Ordering::SeqCst")
    driver(root, source.replace("a.model() == x.model()", "a.model() == old(a.model())"),
           "check", *strict, reject="contract verification failed for consumer::save")
    running = """
use std::sync::atomic::{AtomicU8, Ordering};
pub fn serve(a: &AtomicU8) -> ! {
    loop { a.fetch_add(2, Ordering::SeqCst); }
}
"""
    checked = driver(root, running, "build", *strict)
    require("consumer::serve [WP]" in checked.stderr, checked.stderr)
    driver(root, running.replace("pub fn", "#[alaya::total] pub fn"),
           "check", *strict, reject="consumer::serve")
    # A user-defined type and method with the same names have ordinary bodies.
    driver(root, """
use std::sync::atomic::Ordering;
pub struct Atomic(u16);
impl Atomic {
    pub fn load(&self, _order: Ordering) -> u16 { 0 }
}
pub fn get(a: &Atomic) -> u16 { a.load(Ordering::SeqCst) }
""", "build", *strict)
    data = json.loads(path.read_bytes())
    _, b = entry("get")
    require(b["terminator"][0] == "call", b)


def check_exit_observations(root):
    """The tag, result and final fields are distinct contract observations."""
    strict = ("--lib", "--deny-unverified", "--no-search")
    wrong = """
#[alaya::may_unwind]
#[alaya::ensures(*x == 0)]
pub fn wrong(x: &mut u8) { *x = 42; }
"""
    for flags in [(), ("--release",)]:
        driver(root, wrong, "build", *strict, *flags,
               reject="contract verification failed for consumer::wrong")
    source = """
#[alaya::may_unwind]
#[alaya::total]
#[alaya::ensures(*x == 42)]
#[alaya::ensures(pair.0 == old(*x))]
#[alaya::ensures(pair.1 == old(pair.1))]
#[alaya::ensures((ok && unwound() == 0) || (!ok && unwound() == 1))]
pub fn update(x: &mut u8, ok: bool, pair: &mut (u8, u8)) {
    pair.0 = *x;
    *x = 42;
    assert!(ok);
}
"""
    driver(root, source, "build", *strict, "--release")
    path = ROOT / "target/svr-controls/alaya/contracts/consumer/lib.json"
    f = json.loads(path.read_bytes())["functions"][0]
    # Four input fields, tag, final x, then both fields of the pair.
    require(f["ensures"][0] == ["eq", ["slot", 5], ["int", "42"]], f["ensures"])
    for bad in [source.replace("== 42", "== 1"),
                source.replace("pair.0 == old(*x)", "pair.0 == 42"),
                source.replace("unwound() == 1", "unwound() == 0")]:
        driver(root, bad, "build", *strict, "--release",
               reject="contract verification failed for consumer::update")
    for item in ["#[alaya::ensures(unwound() == 0)]",
                 "#[alaya::may_unwind] #[alaya::requires(unwound() == 0)]",
                 "#[alaya::may_unwind] #[alaya::ensures(old(unwound()) == 0)]"]:
        driver(root, item + " pub fn bad() {}", "build", *strict,
               reject="unwound() requires a may_unwind postcondition")


def check_unwind_results(root):
    """A failed call cannot write a result. Its cleanup retains the old referent."""
    strict = ("--lib", "--deny-unverified", "--no-search", "--release")
    source = """
#[alaya::may_unwind]
#[alaya::total]
#[alaya::ensures((ok && unwound() == 0) || (!ok && unwound() == 1))]
#[alaya::ensures(unwound() == 1 || result == 19)]
pub fn maybe(ok: bool) -> i16 {
    assert!(ok);
    19
}

#[alaya::may_unwind]
#[alaya::total]
#[alaya::ensures((ok && unwound() == 0 && *x == 19) || (!ok && unwound() == 1 && *x == old(*x)))]
#[alaya::ensures(! (unwound() == 0 && !result))]
pub fn set(x: &mut i16, ok: bool) -> bool {
    *x = maybe(ok);
    true
}

#[alaya::may_unwind]
#[alaya::ensures((ok && unwound() == 0 && *x == 19) || (!ok && unwound() == 1 && *x == old(*x)))]
#[alaya::ensures(unwound() == 1 || result)]
pub fn run(x: &mut i16, ok: bool) -> bool {
    set(x, ok)
}

#[alaya::ensures(result == x)]
pub fn identity(x: u64) -> u64 { x }
#[alaya::may_unwind]
#[alaya::ensures(result == x)]
pub fn marked(x: u64) -> u64 { identity(x) }
"""
    checked = driver(root, source, "build", *strict)
    require("consumer::run [TWP inferred]" in checked.stderr, checked.stderr)
    path = ROOT / "target/svr-controls/alaya/contracts/consumer/lib.json"
    original = json.loads(path.read_bytes())

    for which in ("switch", "dest", "payload"):
        data = deepcopy(original)
        blocks = next(f["body"]["blocks"] for f in data["functions"] if f["name"] == "consumer::set")
        call = next(b["terminator"] for b in blocks if b["terminator"][0] == "call")
        kind, _, flag, dispatch, cleanup = call[3]
        require(kind == "outcome", call)
        switch = blocks[dispatch]["terminator"]
        save = blocks[switch[2][0][1]]["statements"][0]
        if which == "switch":
            switch[2][0][1], switch[-1] = cleanup, switch[2][0][1]
            replay(root, data, "incorrect unwind branches")
        else:
            if which == "dest":
                save[1]["local"] = 0
            else:
                save[2][0][1]["local"] = flag
            replay(root, data, "incorrect normal result delivery")

    for claim in ["result == 0", "!(result == 7)", "result == 0 || unwound() == 1"]:
        bad = f"#[alaya::may_unwind] #[alaya::ensures({claim})] pub fn bad() -> i32 {{ panic!() }}"
        driver(root, bad, "build", *strict, reject="contract verification failed for consumer::bad")
    driver(root, source.replace("*x == old(*x)", "*x == 0", 1), "build", *strict,
           reject="contract verification failed for consumer::set")
    driver(root, source + "pub fn loses(ok: bool) -> i16 { maybe(ok) }", "build", *strict,
           reject="caller cannot discard an unwind outcome")


def check_unwind_fields(root):
    """Guard all returned fields, including the one next to the final borrow."""
    strict = ("--lib", "--deny-unverified", "--no-search", "--release")
    source = """
pub struct Packet { pub valid: bool, pub data: (u16, u32) }
#[alaya::may_unwind]
#[alaya::total]
#[alaya::ensures((ok && unwound() == 0) || (!ok && unwound() == 1))]
#[alaya::ensures(unwound() == 1 || (result.valid && result.data.0 == n && result.data.1 == 42))]
pub fn packet(n:u16, ok:bool) -> Packet {
    assert!(ok);
    Packet { valid:true, data:(n,42) }
}
#[alaya::may_unwind]
#[alaya::ensures(unwound() == 1 || (result.0 == n && result.1 == 42))]
pub fn pair(n:u16, ok:bool) -> (u16,u32) { packet(n,ok).data }

#[alaya::may_unwind]
#[alaya::ensures(*tail == 7)]
#[alaya::ensures(unwound() == 1 || (result[0]==a && result[1]==b))]
pub fn sequence(a:u8, b:u8, tail:&mut u8, ok:bool) -> [u8;2] {
    *tail = 7; assert!(ok); [a,b]
}
#[alaya::may_unwind]
#[alaya::ensures(*tail == 7)]
#[alaya::ensures(unwound() == 1 || (result[1]==a && result[0]==b))]
pub fn swap(a:u8, b:u8, tail:&mut u8, ok:bool) -> [u8;2] { sequence(b,a,tail,ok) }
#[alaya::may_unwind]
#[alaya::ensures(*x == 5)]
pub fn empty(x:&mut u8, ok:bool) -> [u8;0] { *x=5; assert!(ok); [] }
"""
    driver(root, source, "build", *strict)
    for claim in ["result.1.1 == 0", "!(result.1.0 == 7)", "result.1.1 == 0 || unwound()==1"]:
        bad = (f"#[alaya::may_unwind] #[alaya::ensures({claim})] "
               "pub fn bad() -> (bool,(u16,u32)) { panic!() }")
        driver(root, bad, "build", *strict, reject="contract verification failed for consumer::bad")
    for ty in ("Box<u8>", "(u8,Box<u8>)", "&mut u8"):
        bad = f"#[alaya::may_unwind] pub fn bad(x:{ty})->{ty} {{ x }}"
        driver(root, bad, "build", *strict, reject="may_unwind requires a plain result")
    print("Checked aggregate returns on normal and exceptional exits", flush=True)


def check_nested_drop(root):
    """A complete object stays live for its outer callback and field glue."""
    source = """
pub struct Child { pub left: u8, pub right: u8 }
impl Drop for Child {
    fn drop(&mut self) { self.right = self.left; }
}
pub struct Middle { pub value: Child, pub enabled: bool }
impl Drop for Middle {
    fn drop(&mut self) { self.value.left = 4; }
}
pub struct Parent { pub rest: Middle, pub other: Child }
impl Drop for Parent {
    fn drop(&mut self) { self.rest.enabled = false; }
}
pub fn consume(data: Parent) -> u8 { data.rest.value.left }
pub fn move_to(data: Parent) -> Parent { data }
pub fn replace(slot: &mut Parent, data: Parent) { *slot = data; }
#[alaya::may_unwind]
pub fn discard(data: Parent) { assert!(data.rest.enabled); }

pub struct Items { pub one: Box<u8>, pub two: Box<u8>, pub count: u8 }
impl Drop for Items {
    fn drop(&mut self) { self.count = 0; }
}
pub fn close(x: Items) -> u8 { x.count }
pub fn refresh(slot: &mut Items, other: Items) { *slot = other; }
"""
    checked = driver(root, source, "build", "--lib", "--release", "--deny-unverified", "--no-search")
    require("consumer::discard" in checked.stderr and "normal and unwind exits" in checked.stderr,
            checked.stderr)
    path = ROOT / "target/svr-controls/alaya/contracts/consumer/lib.json"
    original = json.loads(path.read_bytes())

    def blocks(data, name):
        return next(f["body"]["blocks"] for f in data["functions"] if f["name"] == f"consumer::{name}")

    # Keep the outer call and skip its first child. A complete record
    # cannot silently turn into an arbitrary subset of fields here.
    for name, kind in [("consume", "destroy"), ("close", "drop")]:
        data = deepcopy(original)
        body = blocks(data, name)
        parent = body[0]["terminator"]
        require(parent[0] == "destroy", parent)
        first = body[parent[-1]]["terminator"]
        require(first[0] == kind, first)
        parent[-1] = first[-1]
        replay(root, data, "invalid field destructor order")


def check_owners(root):
    strict = ("--lib", "--deny-unverified")
    source = """
pub fn keep<T>(x:Box<T>) -> Box<T> { x }
pub fn wrap<T>(x:Box<T>) -> Option<Box<T>> { Some(x) }
pub fn empty<T>() -> Option<Box<T>> { None }
#[alaya::total]
pub fn inspect<T>(x:Option<Box<T>>) -> Option<Box<T>> {
    if let Some(value) = x { Some(value) } else { None }
}
"""
    checked = driver(root, source, "build", *strict)
    require("consumer::inspect [TWP]" in checked.stderr, checked.stderr)
    path = ROOT / "target/svr-controls/alaya/contracts/consumer/lib.json"
    data = json.loads(path.read_bytes())
    keep = next(f for f in data["functions"] if f["name"] == "consumer::keep")
    block = keep["body"]["blocks"][0]
    use = next(s[2][0] for s in block["statements"] if s[0] == "assign")
    require(use[0] == "move", use)
    use[0] = "read"
    replay(root, deepcopy(data), "expected a moved owner or None")
    use[:] = ["int", "0"]
    replay(root, deepcopy(data), "null Box")
    driver(root, "pub fn lose<T>(x: Option<Box<T>>) -> Option<Box<T>> { None }",
           "check", *strict, reject="contract verification failed for consumer::lose")

    # No named predicate and no proof module. A public hidden result is
    # unpacked under the caller's frame and then passed through two calls.
    owned = """
pub fn fresh(x:u32) -> Box<u32> { Box::new(x) }
pub fn read(b:Box<u32>) -> u32 { *b }
pub fn pass(b:Box<bool>) -> Box<bool> { b }
pub fn release(b:Box<bool>) { drop(b); }
pub fn pack(a:Box<bool>,b:Box<bool>) -> (Box<bool>,Box<bool>) { (a,b) }
pub fn unpack(pair:(Box<bool>,Box<bool>)) -> Box<bool> { pair.1 }
#[alaya::ensures(result == y)]
pub fn replace(x:u32,y:u32) -> u32 { let mut b = Box::new(x); *b = y; *b }
pub fn relay(x:u32, other:Box<bool>) -> u32 {
    let b = fresh(x);
    release(pass(other));
    read(b)
}
pub fn outer(x:u32) -> u32 { relay(x, Box::new(true)) }
pub fn repeated(x:u32) -> Box<u32> {
    let b = fresh(x);
    let y = read(b);
    fresh(y)
}
pub fn indirect(x:u32) -> u32 { outer(x) }
pub fn switch(a:Option<Box<u32>>, b:Option<Box<u32>>) -> (Option<Box<u32>>,Option<Box<u32>>) {
    (b,a)
}
pub fn conditional(x: Option<Box<u32>>) { drop(switch(None,x)); }
"""
    checked = driver(root, owned, "build", *strict, "--release", "--no-search")
    require("consumer::indirect [TWP inferred]" in checked.stderr, checked.stderr)
    data = json.loads(path.read_bytes())
    altered = deepcopy(data)
    pack = next(f for f in altered["functions"] if f["name"] == "consumer::pack")
    args = next(s[2] for b in pack["body"]["blocks"] for s in b["statements"]
                if s[0] == "assign" and len(s[2]) == 2)
    args[1] = args[0]
    replay(root, altered, "uninitialized field")
    make = next(f for f in data["functions"] if f["name"] == "consumer::fresh")
    api = make["evidence"]["public"]
    require(api["heap_budget"] > 0 and api["implicit_resources"], api)
    bound = api["allocation_bound"]
    require(bound > 0, api)
    api["allocation_bound"] = 0
    replay(root, deepcopy(data), "stale or altered CFG plan")
    api["allocation_bound"] = bound
    api["heap_budget"] -= 1
    replay(root, deepcopy(data), "stale or altered CFG plan")
    api["heap_budget"] += 1
    api.pop("implicit_resources")
    replay(root, deepcopy(data), "stale or altered CFG plan")
    # The slot transfers ownership, but deliberately hides the final
    # contents. Only an explicit stronger contract could prove this.
    driver(root, owned.replace("pub fn indirect", "#[alaya::ensures(result == x)] pub fn indirect"),
           "check", *strict, reject="contract verification failed for consumer::indirect")


def check_projections(root):
    source = """
#[repr(C)]
pub struct Elem<A> { payload: A, link: Option<Box<Elem<A>>> }
pub fn view<A>(root: &mut Option<Box<Elem<A>>>) -> Option<&mut A> {
    match root {
        Some(elem) => Some(&mut elem.payload),
        None => None,
    }
}
"""
    strict = ("--lib", "--deny-unverified", "--no-search")
    checked = driver(root, source, "build", *strict)
    require("consumer::view [TWP inferred]" in checked.stderr, checked.stderr)
    path = ROOT / "target/svr-controls/alaya/contracts/consumer/lib.json"
    data = json.loads(path.read_bytes())
    f = data["functions"][0]
    blocks = f["body"]["blocks"]
    loan = next(s[1] for b in blocks for s in b["statements"] if s[0] == "pack")
    last = next(l for l in f["loans"]
                if blocks[l["issued"][0]]["statements"][l["issued"][1]][1] == loan)
    # Removing the capability immediately before returning still leaves
    # all the pointer bytes intact. The return must check the live chain.
    last["ends"].append(next([i, len(b["statements"])] for i, b in enumerate(blocks)
                             if b["terminator"] == ["return"]))
    replay(root, deepcopy(data), "no live loan for _0")
    last["ends"].pop()
    f["body"]["signature"]["result"]["kind"][2] = "bool"
    replay(root, deepcopy(data), "wrong projection result")
    driver(root, source.replace("#[repr(C)]", ""), "check", *strict,
           reject="stable field prefix")

    driver(root, source + """
pub fn present(xs: &mut Option<Box<Elem<u16>>>) -> bool {
    match view(xs) { None => false, Some(_) => true }
}
pub fn another(xs: &mut Option<Box<Elem<bool>>>) -> bool {
    match view(xs) { None => false, Some(_) => true }
}
""", "build", *strict)
    data = json.loads(path.read_bytes())
    items = {f["name"].removeprefix("consumer::"): f for f in data["functions"]}
    require(len(items) == 5, list(items))
    for caller, ty in [("present", "u16"), ("another", "bool")]:
        instance = items[f"view::<{ty}>"]
        require(instance["body"]["signature"]["result"]["kind"][2] == ty, instance)
        require(items[caller]["imports"] == [instance["identity"]], items[caller])
    items["another"]["imports"] = items["present"]["imports"]
    replay(root, data, "incompatible reference type")


def check_captures(root):
    strict = ("--lib", "--deny-unverified", "--no-search")
    body = """
pub fn conditional(seed:u32, x:u32) -> u32 {
    let run = move |n:u32| { if n == seed { loop {} } n };
    run(x)
}
"""
    out = driver(root, body, "build", *strict)
    require("consumer::conditional [WP]" in out.stderr and
            "consumer::conditional::{closure#0} [WP]" in out.stderr, out.stderr)
    driver(root, "#[alaya::total]\n" + body, "check", *strict, reject="total correctness required")
    driver(root, "#[alaya::ensures(result == x)]\n" + body, "check", *strict)
    driver(root, "#[alaya::ensures(result == seed)]\n" + body, "check", *strict,
           reject="contract verification failed for consumer::conditional")
    # A closed loop may be omitted when computing a result equation.
    # Its safety obligations still apply, even in partial mode.
    driver(root, body.replace("loop {}", "loop { assert!(n != seed); }"), "check", *strict,
           reject="contract verification failed for consumer::conditional::{closure#0}")
    # A loop with an exit may overwrite the result on the last iteration.
    returning = """
pub fn countdown(mut n:u8) -> u8 { while n > 0 { n -= 1; } n }
#[alaya::ensures(result == n)]
pub fn bad(n:u8) -> u8 { countdown(n) }
"""
    driver(root, returning, "check", *strict, reject="contract verification failed for consumer::bad")
    # The second call sees the updated environment, including when the
    # callback under scrutiny has no name or explicit Rust contract.
    wrong = """
#[alaya::ensures(result == seed)]
pub fn changed(seed:u32, x:u32) -> u32 {
    let mut s = seed;
    let mut put = move |n:u32| { let old = s; s = n; old };
    put(x);
    put(0)
}
"""
    driver(root, wrong, "check", *strict, reject="contract verification failed for consumer::changed")


def check_recursion(root):
    strict = ("--lib", "--deny-unverified")
    body = """#[alaya::ensures(result == 0)]
pub fn wait(n: u8) -> u8 {
    if n == 0 { loop {} } else { wait(n-1) }
}
"""
    checked = driver(root, body, "build", *strict)
    require("consumer::wait [WP]" in checked.stderr, checked.stderr)
    driver(root, "#[alaya::total]\n" + body, "check", *strict, reject="recursive calls")
    driver(root, body.replace("wait(n-1)", "wait(n)"), "check", *strict,
           reject="recursive calls")
    driver(root, "pub fn down(n:u64) { if n>0 {down(n-1);} }", "check", *strict,
           reject="contract verification failed for consumer::down")
    driver(root, "#[alaya::requires(n<=100)] #[alaya::total] "
           "pub fn down(n:u64) { if n>0 {down(n-1);} }", "check", *strict)
    # The mathematical rank may count up to zero, up to a field limit,
    # or down through negative values. Include both signed endpoints.
    signed = """
#[alaya::requires(-100 <= x && x <= 0)]
#[alaya::ensures(result == 0)]
pub fn rise(x:i64) -> i64 { if x<0 {rise(x+1)} else {x} }
#[alaya::ensures(result == i8::MIN)]
pub fn fall(x:i8) -> i8 { if x>i8::MIN {fall(x-1)} else {x} }
#[alaya::ensures(result == u8::MAX)]
pub fn fill(x:u8) -> u8 { if x<u8::MAX {fill(x+1)} else {x} }
"""
    passed = driver(root, signed, "check", *strict)
    for f in ("rise", "fall", "fill"):
        require(f"consumer::{f} [TWP inferred]" in passed.stderr, passed.stderr)
    # A valid sample cannot discharge a reachable call on a different path.
    driver(root, "pub fn stuck(x:u8){ if x<10 {let n=if x==4 {x} else {x+1}; stuck(n);} }",
           "check", *strict, reject="recursive calls")
    # One edge preserves the counter. A phase breaks ties within the component.
    alternating = """
pub fn left(x:u8) -> u8 { if x==0 {0} else {right(x-1)} }
pub fn right(x:u8) -> u8 { if x==0 {0} else {left(x)} }
pub fn caller(x:u8) -> u8 { left(x) }
pub fn other(x:u8) -> u8 { x }
"""
    passed = driver(root, alternating, "build", *strict)
    for f in ("left", "right", "caller"):
        require(f"consumer::{f} [TWP inferred]" in passed.stderr, passed.stderr)
    # A cycle of ties has no phase ordering. An increasing edge can also
    # cancel the decrease on its peer, despite one edge making progress.
    stalled = alternating.replace("right(x-1)", "right(x)")
    cancelled = alternating.replace("else {left(x)}", "else if x<255 {left(x+1)} else {0}")
    for bad in (stalled, cancelled):
        p = driver(root, bad, "build", *strict, "--message-format=json", "--keep-going",
                   reject="recursive calls")
        verified = [m["name"] for m in map(json.loads, p.stdout.splitlines())
                    if m["reason"] == "svr-function" and m["status"] == "Verified"]
        require(verified == ["consumer::other"], verified)
    print("Checked recursive components, stack bounds and independent WP obligations", flush=True)


def check_declared_ranks(root):
    strict = ("--lib", "--deny-unverified")
    # The shared counter occupies different slots. The recursive phase
    # changes even though the second call forwards that counter unchanged.
    source = """
#[alaya::decreases(2 * n)]
#[alaya::total]
#[alaya::ensures(result == x)]
pub fn left(x:u8, n:u8) -> u8 { if n==0 { x } else { right(n-1, x) } }
#[alaya::ensures(result == y)]
#[alaya::decreases(2 * m + 1)]
pub fn right(m:u8, y:u8) -> u8 { left(y, m) }
#[alaya::decreases(n)]
pub fn wait(n:u8) { if n > 0 {wait(n - 1);} else {loop {}} }
"""
    checked = driver(root, source, "build", *strict)
    for name, mode in (("left", "TWP"), ("right", "TWP inferred"), ("wait", "WP")):
        require(f"consumer::{name} [{mode}]" in checked.stderr, checked.stderr)
    data = json.loads((ROOT / "target/svr-controls/alaya/contracts/consumer/lib.json").read_bytes())
    for f in data["functions"]:
        cert = f["evidence"]
        require(f["decreases"] == cert["decreases"] and "decreases" not in cert["public"], f)
    wait = next(f for f in data["functions"] if f["name"] == "consumer::wait")
    # Deleting a valid declaration must invalidate the receipt, even
    # when inference could reconstruct the same proof from scratch.
    require(wait["decreases"] == ["slot", 0], wait)
    wait["decreases"] = None
    replay(root, data, "stale or altered CFG plan")
    wait["decreases"] = ["slot", 1]
    replay(root, data, "invalid operand")
    wait["decreases"] = wait["evidence"]["decreases"] = ["int", "0"]
    replay(root, data, "recursive calls")
    driver(root, source.replace("2 * m + 1", "2 * m"), "check", *strict,
           reject="recursive calls")
    # Partial annotation of a group fixes the declared rank and leaves
    # inference free to choose the other member's rank.
    pair = """#[alaya::decreases(n)]
pub fn even(n:u8) -> bool { n == 0 || odd(n - 1) }
pub fn odd(n:u8) -> bool { n != 0 && even(n - 1) }
"""
    driver(root, pair, "check", *strict)
    driver(root, pair.replace("decreases(n)", "decreases(0)"), "check", *strict,
           reject="recursive calls")
    down = "pub fn down(n:u8){ if n>0 { down(n-1); } }"
    for mode in ("", "#[alaya::total]"):
        driver(root, mode + "#[alaya::decreases(0)]" + down, "check", *strict,
               reject="recursive calls")
        driver(root, mode + "#[alaya::decreases(n + 4294967296)]" +
               down.replace("u8", "u64"), "check", *strict, reject="for the stack reservation")
    driver(root, "#[alaya::decreases(result)] pub fn last(n:u8)->u8{if n>0{last(n-1)}else{0}}",
           "check", *strict, reject="result is not available")
    driver(root, "#[alaya::decreases(n > 0)]" + down, "check", *strict,
           reject="requires an integer")
    driver(root, "#[alaya::decreases(n)]" * 2 + down, "check", *strict,
           reject="duplicate recursive decreases clause")
    driver(root, "#[alaya::decreases(n)] pub fn id(n:u8)->u8{n}", "check", *strict,
           reject="function-level decreases clause requires recursion")
    print("Checked declared recursive measures, mixed inference and stale receipts", flush=True)


def check_recursive_modes(root):
    strict = ("--lib", "--deny-unverified", "--message-format=json")
    # A component need not have a single mode. The call to slow is
    # unreachable under fast's precondition. Making it reachable must
    # invalidate both fast's TWP and every client that relied on it.
    mixed = """
#[alaya::requires(n < 10)]
#[alaya::total]
pub fn fast(n: u8) { if n > 10 { slow(n - 1); } }
pub fn slow(n: u8) { if n > 0 && n <= 10 { fast(n - 1); } else { loop {} } }
#[alaya::requires(n < 10)]
pub fn run(n: u8) { fast(n); }
pub fn wait(n: u8) { slow(n); }
"""
    got = modes(driver(root, mixed, "build", *strict))
    require(got == {"fast": ("total", "total"), "slow": ("partial", "partial"),
                    "run": ("partial", "total"), "wait": ("partial", "partial")}, got)
    data = json.loads((ROOT / "target/svr-controls/alaya/contracts/consumer/lib.json").read_bytes())
    slow = next(f for f in data["functions"] if f["name"] == "consumer::slow")
    slow["evidence"]["public"]["correctness"] = "total"
    replay(root, data, "stale or altered CFG plan")
    reachable = mixed.replace("n > 10", "n > 0")
    driver(root, reachable, "check", *strict, reject="recursive calls")
    got = modes(driver(root, reachable.replace("#[alaya::total]", ""), "build", *strict))
    require(got == dict.fromkeys(("fast", "slow", "run", "wait"), ("partial", "partial")), got)
    print("Checked mixed recursive guarantees and invalidation across callers", flush=True)


def check_increase(root):
    """Either tie-breaking policy is legal. Both choosing the smaller field
    and leaving the pair unchanged violate the same client contract."""
    src = ROOT / "examples/borrowing/src"
    client = (src / "client.rs").read_text().split("use crate::larger_mut;", 1)[1]
    safe = (src / "safe.rs").read_text()
    raw = (src / "raw.rs").read_text()
    left = (src / "first.rs").read_text().replace("fn first(", "fn larger_mut(")
    strict = ("check", "--lib", "--deny-unverified")
    for provider in (safe, raw):
        driver(root, provider + client, *strict)
    for broken in (left + client, safe + client.replace("+= 1", "+= 0")):
        driver(root, broken, *strict, reject="contract verification failed for consumer::increase_max")


def check_views(root):
    """An unrelated owner, field count and loan with a write before return."""
    project = """
#[alaya::ensures(p.0 == old(p.0) && p.1 == 7 && p.2 == old(p.2))]
#[alaya::ensures(refers_to(result, p.2) && *result == old(p.2))]
pub fn reserve(p: &mut (u8, u8, u8)) -> &mut u8 {
    p.1 = 7;
    &mut p.2
}

#[alaya::ensures(p.0 == old(p.0) && p.1 == 7 && p.2 == z)]
pub fn fill(p: &mut (u8, u8, u8), z: u8) { *reserve(p) = z; }
"""
    strict = ("check", "--lib", "--deny-unverified")
    checked = driver(root, project, *strict)
    for name in ("reserve", "fill"):
        require(f"Verified contract of consumer::{name}" in checked.stderr, checked.stderr)
    wrong = project.replace("result, p.2", "result, p.0")
    driver(root, "#[alaya::requires(p.0 == p.2)]\n" + wrong, *strict,
           reject="contract verification failed for consumer::reserve")
    driver(root, project.replace("p.2 == z", "p.0 == z"), *strict,
           reject="contract verification failed for consumer::fill")
    driver(root, project.replace("old(p.2)", "old(*result)"), *strict,
           reject="result is not available")
    driver(root, project.replace("p.2) && *result", "p.2 + 0) && *result"), *strict,
           reject="expected a field of the input owner")
    driver(root, "#[alaya::requires(refers_to(result, p.2))]\n" + project, *strict,
           reject="refers_to requires a returned mutable reference in a postcondition")


def check_typed_views(root):
    """The compatible subobjects are non-contiguous and have the same Rust type."""
    project = """
pub struct Mixed { pub tag: bool, pub left: u32, pub count: usize, pub right: u32 }

#[alaya::ensures((b && refers_to(result, p.left)) || (!b && refers_to(result, p.right)))]
#[alaya::ensures(p.tag == old(p.tag) && p.count == old(p.count))]
pub fn pick(p: &mut Mixed, b: bool) -> &mut u32 {
    if b { &mut p.left } else { &mut p.right }
}

#[alaya::ensures((b && p.left == z) || (!b && p.right == z))]
#[alaya::ensures(p.tag == old(p.tag) && p.count == old(p.count))]
pub fn fill(p:&mut Mixed, b:bool, z:u32) { *pick(p,b) = z; }

pub fn count(p:&mut Mixed) -> &mut usize { &mut p.count }

#[alaya::ensures(p.count == z)]
pub fn reset(p:&mut Mixed, z:usize) { *count(p) = z; }
"""
    strict = ("check", "--lib", "--deny-unverified")
    ok = driver(root, project, *strict)
    require("Verified safety of consumer::count" in ok.stderr, ok.stderr)
    for name in ("pick", "fill", "reset"):
        require(f"Verified contract of consumer::{name}" in ok.stderr, ok.stderr)
    swapped = project.replace("if b {", "if !b {")
    driver(root, swapped, *strict, reject="contract verification failed for consumer::pick")
    # A u64 and usize have equal byte width but different Rust types.
    # An unrelated same-layout field must not become a possible call result.
    other = project.replace("pub tag: bool", "pub tag: u64")
    driver(root, other, *strict)


def check_methods(root):
    """Bind a trait promise to the resolved item, for values and for loans."""
    source = """
use alaya::spec::math::{Int, Prop};
type Slots = (u16, u16, u16);
#[alaya::model]
pub trait Access {
    #[ghost]
    fn matches_cell(x: Int, y: Int) -> Prop;
    #[ensures(field_of(result, storage))]
    #[ensures(Self::matches_cell(storage.entry.2, result.entry))]
    fn take(storage: &mut Slots) -> &mut u16;
    #[ensures(Self::matches_cell(last, result))]
    fn read(a: u16, b: u16, last: u16) -> u16;
}

pub struct Tail;
#[alaya::model]
impl Access for Tail {
    #[ghost]
    fn matches_cell(x: Int, y: Int) -> Prop { x == y }
    fn take(storage: &mut Slots) -> &mut u16 { &mut storage.2 }
    fn read(_a: u16, _b: u16, last: u16) -> u16 { last }
}
"""
    strict = ("check", "--lib", "--deny-unverified")
    good = driver(root, source, *strict)
    require(good.stderr.count("Verified contract of consumer::") == 2, good.stderr)
    for old, new in (("storage.2 }", "storage.0 }"), ("{ last }", "{ _b }"),
                     ("x == y", "x < y")):
        driver(root, source.replace(old, new), *strict,
               reject="contract verification failed for consumer::")
    driver(root, source.replace("storage.entry.2", "storage.entry.3"), *strict,
           reject="invalid field_of argument or projection")


def replay(root, data, reason):
    # Single-function controls retain just the direct evidence used by
    # the surviving annotations, including after proof-marker mutations.
    used = {u[0] for f in data["functions"] for u in f["using"]}
    used.update(e[1] for f in data["functions"] for script in f["proofs"]
                for _, e in script[3] if isinstance(e, list) and e[0] in ("theorem", "derive"))
    data["libraries"] = [lib for lib in data["libraries"] if lib[0] in used]
    file = root / "proposal.json"
    file.write_text(json.dumps(data))
    run("lake", "env", CHECK, "check-program", file, reject=reason)
    print("Rejected wire mutation", reason, flush=True)


def mutate(root, data):
    def item(name):
        f = next(f for f in data["functions"] if f["name"] == "consumer::" + name)
        d = deepcopy(data)
        d["functions"] = [deepcopy(f)]
        return d, d["functions"][0]

    result = {"local": 0, "projection": []}
    old, _ = item("one")
    for version in (f"svr/program/{n}" for n in range(1, 25)):
        old["format"] = version
        replay(root, old, "wrong program version")
    d, one = item("one")
    one["identity"] = "A" * 32
    replay(root, d, "invalid rustc definition identity")
    d, one = item("one")
    one["body"]["blocks"][0]["statements"] = [["assign", result, [["predicate", [], []]]]]
    replay(root, d, "unknown scalar operation predicate")
    d, one = item("one")
    math = ["add", ["int", "0"], ["int", "1"]]
    one["body"]["blocks"][0]["statements"] = [["assign", result, [math]]]
    replay(root, d, "arithmetic requires a machine instruction")
    d, one = item("one")
    one["ensures"] = [["deref", 1, 0]]
    replay(root, d, "unknown scalar operation deref")
    for index, value, reason in [(2, "eq", "invalid arithmetic operation"),
                                 (5, 0, "invalid MIR statement")]:
        d, inc = item("only_pre")
        [op] = [s for b in inc["body"]["blocks"] for s in b["statements"]
                if s[0] == "arithmetic"]
        require(op[2] == "add" and op[5] is True, op)
        op[index] = value
        replay(root, d, reason)
    d, cut = item("cut")
    block, slot = cut["proofs"][0][1]
    require(cut["body"]["blocks"][block]["statements"][slot] == ["marker"], cut)
    cut["body"]["blocks"][block]["statements"][slot].append(0)
    replay(root, d, "invalid MIR statement")
    d, cut = item("cut")
    cut["proofs"].append(deepcopy(cut["proofs"][0]))
    replay(root, d, "ambiguous proof script")
    d, cut = item("cut")
    cut["body"]["blocks"][block]["statements"][slot].append(cut["proofs"][0][2])
    replay(root, d, "invalid MIR statement")
    stale = "stale or altered CFG plan, public interface or compiler binding"
    d, step = item("step")
    branch = next(row for row in step["evidence"]["plan"] if len(row[3]) == 2)
    branch[3].pop()
    replay(root, d, stale)
    d, step = item("step")
    step["evidence"]["plan"][-1][2] = 0
    replay(root, d, stale)
    d, one = item("one")
    one["evidence"]["identity"] = "0" * 32
    replay(root, d, stale)
    d, one = item("one")
    one["evidence"]["public"]["signature"]["result"]["kind"] = ["int", "i8"]
    replay(root, d, stale)
    d, cut = item("cut")
    cut["proofs"][0][1][1] += 1
    replay(root, d, "detached proof marker")
    d, cut = item("cut")
    cut["proofs"].clear()
    replay(root, d, "missing proof script")
    d, cut = item("cut")
    cut["proofs"][0][3][0][0][1][0] = "move"
    replay(root, d, "proof observations cannot move a place")
    d, cut = item("cut")
    cut["proofs"][0][2] = []
    replay(root, d, "moved or out-of-scope place")
    d, cut = item("cut")
    cut["proofs"][0][3][1][1][2] = "absent"
    replay(root, d, "does not export absent")
    d, cut = item("cut")
    cut["proofs"][0][3][1][1][1] = "arbitrary.name"
    replay(root, d, "missing proof module")
    d, cut = item("cut")
    cut["proofs"][0][3][1][1][4] = [["int", "1"]]
    replay(root, d, "unknown local theorem premise")
    # Replacing rustc's allocation with a deallocation must stop the first
    # write, independently of the unchanged NLL points and proof markers.
    for name, pointer, error in [("local_state", False, "unallocated local"),
                                 ("first", True, "unallocated pointer")]:
        d, fn = item(name)
        body = fn["body"]
        offset = 1 + len(body["signature"]["parameters"])
        sites = [s for block in body["blocks"] for s in block["statements"]
                 if s[0] == "live" and
                 (body["locals"][s[1] - offset]["kind"][0] in ("mut", "raw")) == pointer]
        require(sites, (name, pointer))
        sites[0][0] = "dead"
        replay(root, d, error)
    d, bump = item("bump")
    block, slot = bump["loans"][0]["issued"]
    instr = bump["body"]["blocks"][block]["statements"][slot]
    require(len(instr) == 3 and instr[0] == "borrow", instr)
    instr.insert(1, 0)
    replay(root, d, "invalid MIR statement")
    d, bump = item("bump")
    bump["loans"].append({**bump["loans"][0], "id": len(bump["loans"])})
    replay(root, d, "multiple loans at reservation")
    d, bump = item("bump")
    bump["loans"][0]["id"] = 5
    replay(root, d, "invalid compiler loan index")
    d, bump = item("bump")
    bump["loans"].clear()
    replay(root, d, "borrow without compiler loan")
    d, bump = item("bump")
    bump["body"]["loans"] = bump["loans"]
    replay(root, d, "unknown field loans")
    d, bump = item("bump")
    bump["loans"][0]["ends"] = []
    replay(root, d, "unresolved local loan at return")
    d, first = item("first")
    owner = first["body"]["signature"]["parameters"][0]["kind"][1]
    owner["kind"][1][0]["ty"]["kind"] = ["int", "i8"]
    replay(root, d, "invalid borrowed place")
    d, first = item("first")
    first["body"]["signature"]["result"]["kind"][1]["kind"] = ["int", "i8"]
    replay(root, d, "no compatible returned field")
    d, bump = item("bump")
    loan = bump["loans"][0]
    b, i = loan["issued"]
    loan["ends"].append([b, i + 1])
    replay(root, d, "no live loan")
    d, bump = item("bump")
    bump["loans"][0]["issued"][1] += 1
    replay(root, d, "missing borrow at reservation")
    d, bump = item("bump")
    # Writing through the suspended parent cannot replace a child access.
    block = bump["body"]["blocks"][0]
    i = bump["loans"][0]["issued"][1]
    block["statements"][i+1] = ["assign", {"local": 1, "projection": ["deref"]}, [["int", "1"]]]
    replay(root, d, "access to a suspended place")
    d, one = item("one")
    one["body"]["blocks"][0]["terminator"] = ["goto", 0]
    replay(root, d, "stale or altered CFG plan")
    d, one = item("one")
    one["body"]["blocks"][0]["terminator"] = ["goto", 999]
    replay(root, d, "unknown basic block")
    d, one = item("one")
    one["body"]["blocks"][0]["statements"] = []
    replay(root, d, "uninitialized field")
    d, one = item("one")
    one["body"]["blocks"].append({"statements": [["marker"]], "terminator": ["unreachable"]})
    one["proofs"] = [["proof", [1, 0], [], [[None, "auto"]]]]
    replay(root, d, "unreachable in the normal control-flow graph")
    d, one = item("one")
    one["body"]["blocks"].append({"statements": [["marker"]], "terminator": ["return"]})
    replay(root, d, "missing proof script")
    for name, reason in [("copy", "access to a suspended place"),
                         ("lend", "overlapping mutable arguments")]:
        d = deepcopy(data)
        fn = next(f for f in d["functions"] if f["name"] == "consumer::" + name)
        loan = fn["loans"][0]
        require(loan["activation"] is not None, loan)
        if name == "copy":
            # Activating at reservation deprives the parent of its later read.
            loan["activation"] = None
        else:
            call = fn["body"]["blocks"][loan["activation"][0]]["terminator"]
            require(call[0] == "call" and call[2][0][0] == "mut", call)
            call[2][1] = call[2][0]
        replay(root, d, reason)


def exercise(root):
    (root / "src").mkdir()
    shutil.copyfile(ROOT / "rust-toolchain.toml", root / "rust-toolchain.toml")
    manifest = root / "Cargo.toml"
    manifest.write_text("""[workspace]
[package]
name = "consumer"
edition = "2024"
version = "0.0.0"
""")
    strict = ("check", "--lib", "--deny-unverified")
    plain = """pub fn maximum(a:i32,b:i32) -> i32 { if a>b { a } else { b } }
pub struct Counter(i32);
impl Counter { pub fn value(self) -> i32 { self.0 } }
pub fn zero() -> i32 { Counter(0).value() }
pub fn __alaya_contract() -> i32 { 1 }
pub fn ordinary() {
    const __ALAYA_PROOF: () = { const __ALAYA_SCRIPT: &str = "_"; };
    let _site = __ALAYA_PROOF;
    assert!(__alaya_contract() == 1);
}
"""
    checked = driver(root, plain, *strict)
    require("Verified safety of consumer::maximum" in checked.stderr and
            "value" in checked.stderr and "consumer::zero" in checked.stderr and
            "consumer::__alaya_contract" in checked.stderr and "consumer::ordinary" in checked.stderr,
            checked.stderr)
    # A completely ordinary project has no alaya dependency or attributes.
    driver(root, "pub fn bad(x:u8)->u8{x+1}", "check", "--release", reject="consumer::bad")
    driver(root, "pub fn bad(x:u8){ assert!(x<127); }", "check", reject="consumer::bad")
    partial = "pub fn value()->u8{1} pub fn spin(){loop {}}"
    proc = driver(root, partial, "check", "--message-format=json")
    statuses = {m["name"]: m["status"] for m in map(json.loads, proc.stdout.splitlines())
                if m["reason"] == "svr-function"}
    require(statuses == {"consumer::value": "Verified", "consumer::spin": "Verified"}, statuses)
    driver(root, partial, *strict)
    loops = "\n".join(f"pub fn unsupported{i}(x: f64) -> f64 {{ x }}" for i in range(6))
    summary = driver(root, loops, "check", "--message-format=json")
    events = [m for m in map(json.loads, summary.stdout.splitlines()) if m["reason"] == "svr-function"]
    require("6 unsupported functions" in summary.stderr and
            summary.stderr.count("Unsupported consumer::unsupported") == 3 and
            len(events) == 6 and all(e["status"] == "Unsupported" for e in events), summary.stderr)
    detail = driver(root, loops, "check", "-v")
    require(detail.stderr.count("Unsupported consumer::unsupported") == 6, detail.stderr)
    with manifest.open("a") as f:
        f.write(f'[dependencies]\nalaya={{path={json.dumps(str(ROOT / "crates/alaya"))}}}\n')
    check_modes(root)
    check_recursion(root)
    check_declared_ranks(root)
    check_recursive_modes(root)
    check_arrays(root)
    check_shared(root)
    check_atomics(root)
    check_owners(root)
    check_exit_observations(root)
    check_unwind_results(root)
    check_unwind_fields(root)
    check_nested_drop(root)
    check_projections(root)
    check_captures(root)
    check_client_replay(root)
    check_increase(root)
    check_views(root)
    check_typed_views(root)
    check_methods(root)
    inline = (ROOT / "examples/getting-started/examples/inline.rs").read_text().split("fn main()")[0]
    valid = inline + """
pub fn three() -> u8 { two() + 1 }
pub fn maximum(x:u8,y:u8) -> u8 { if x > y { x } else { y } }
pub fn from_summary(x:u8,y:u8) {
    let z = maximum(x,y);
    proof!(z >= x && z >= y, {auto()});
}
pub fn join(b:bool, x:u8) -> u8 {
    let y;
    if b { y=x; } else { y=1; }
    proof! {
        assert!(b ==> y == x, auto());
        assert!(!b ==> y == 1, auto());
        auto()
    }
    y
}
pub fn disjoint(pair:&mut (u8,u8)) {
    let a = &mut pair.0;
    let b = &mut pair.1;
    *a=2;
    *b=3;
    proof!(*a < *b, {auto()});
    *a = *b;
    proof!(pair.0 == 3 && pair.1 == 3, {auto()});
}
pub struct Cell(i32);
pub fn reinit(mut x: Cell) -> i32 {
    let y = x;
    x = Cell(4);
    proof!(x.0 == 4, { auto() });
    y.0
}
pub fn partial(x: (Cell, u8)) -> u8 {
    let _moved = x.0;
    proof!(x.1 <= 255, { auto() });
    x.1
}
impl Cell { fn set(&mut self, v:i32) { self.0 = v; } }
pub fn copy(c:&mut Cell) { c.set(c.0); }
pub fn first(x:&mut (u8,u8)) -> &mut u8 { &mut x.0 }
fn both(a:&mut u8, b:&mut u8) { *a = 2; *b = 3; }
pub fn lend(a:&mut u8, b:&mut u8) { both(a,b); }
pub fn implies(x:u8) { proof!(x < 255 ==> x + 1 <= 255, { auto() }); }
pub fn reflexive(x:u8) -> u8 {
    proof! {
        let h: proof!(x == x) = auto();
        assert!(x == x, h);
        assert!(x <= x, Int::le_refl(x));
        auto()
    }
    x
}
#[alaya::requires(*x <= 253)]
#[alaya::ensures(*x == old(*x) + 2)]
pub fn nested(x:&mut u8) {
    let y = &mut *x;
    *y += 1;
    proof!(*x <= 254, { auto() });
    inc(x);
}
#[alaya::requires(x < 255)]
pub fn only_pre(x:u8) -> u8 { x+1 }

// This is a mathematical fact even at x = 255, where the corresponding
// unguarded executable addition would fail the machine range check.
pub fn proof_arithmetic(x: u8) -> u8 {
    proof!(x + 1 > x, { auto() });
    x
}

pub fn local_state(x:u8) -> u8 {
    let mut n = x;
    if n < 254 {
        proof!(n < 254, { auto() });
        n += 1;
        proof!(n == x + 1, { auto() });
    }
    n
}
"""
    driver(root, valid, "build", "--lib", "--deny-unverified")
    path = ROOT / "target/svr-controls/alaya/contracts/consumer/lib.json"
    saved = path.read_bytes()
    data = json.loads(saved)
    require(data["format"] == "svr/program/28", data["format"])
    require(all("blocks" in f["body"] for f in data["functions"]), "missing CFG")
    f = next(f for f in data["functions"] if f["name"] == "consumer::nested")
    require("loans" not in f["body"] and "proofs" not in f["body"], f["body"])
    loans = f["loans"]
    require(len(loans) >= 2 and all(l["ends"] for l in loans), loans)
    mutate(root, data)
    bad = """use alaya::proof;
pub fn bad(x: u8) -> u8 {
    if x < 255 {
        proof! { _ }
        x + 1
    } else { x }
}
"""
    hole = driver(root, bad, "build", "--message-format=json", reject="has an open VC")
    messages = [m for m in map(json.loads, hole.stdout.splitlines())
                if m["reason"] == "compiler-message" and "open VC" in m["message"]["message"]]
    [msg] = messages
    [span] = msg["message"]["spans"]
    require(span["line_start"] == 4 and span["column_start"] == 9, span)
    require("entry(x) < 255" in msg["message"]["message"], msg)
    require(path.read_bytes() == saved, "proof hole replaced a verified program")
    mixed = """pub fn bad(x:u8)->u8 { x+1 }
pub fn chained(x:u8)->u8 { bad(x) }
pub fn other(x:u8)->u8 { x-1 }
pub fn one()->u8 { 1 }
pub fn two()->u8 { one()+1 }
pub fn borrowed(x:&mut u8) {
    let y=&mut *x;
    alaya::proof!(*x <= 7,{auto()});
    *y=1;
}
pub fn spin(){loop {}}
"""
    failed = driver(root, mixed, "build", "--lib", "--message-format=json", "--keep-going",
                    reject="verification failed with 3 errors")
    events = list(map(json.loads, failed.stdout.splitlines()))
    coverage = {e["name"]: e["status"] for e in events if e["reason"] == "svr-function"}
    require(coverage == {"consumer::bad": "Unproved", "consumer::other": "Unproved",
                         "consumer::chained": "Unproved", "consumer::borrowed": "Failed",
                         "consumer::one": "Verified", "consumer::two": "Verified",
                         "consumer::spin": "Verified"}, coverage)
    [failed_borrow] = [e["message"] for e in events if e["reason"] == "compiler-message"
                       and "suspended place" in e["message"]["message"]]
    require(failed_borrow["spans"][0]["line_start"] == 8, failed_borrow)
    require(path.read_bytes() == saved, "partial graph replaced a verified program")
    driver(root, bad.replace("proof! { _ }", "proof!(x < 7, { auto() });"),
           "check", reject="could not discharge its VC")
    driver(root, bad.replace("proof! { _ }", "proof! { nonexistent() }"),
           "check", reject="unsupported inline proof evidence")
    driver(root, bad.replace("proof! { _ }", "proof!(later == 0, {auto()}); let later = 0;"),
           "check", reject="out-of-scope binding")
    driver(root, "pub fn f(){let x:u8; alaya::proof!(x==x,{auto()}); x=1;}",
           "check", reject="uninitialized field")
    driver(root, "pub struct N(i32); pub fn f(x:N)->i32{let y=x; "
           "alaya::proof!(x.0==y.0,{auto()}); y.0}", "check", reject="uninitialized field")
    driver(root, "pub struct N(i32); pub fn f(x:(N,N))->i32{let y=x.0; "
           "alaya::proof!(x.0.0==y.0,{auto()}); x.1.0}", "check", reject="uninitialized field")
    for decl, field in [("{ hidden: i16 }", "hidden"), ("(i16);", "0")]:
        driver(root, "mod secret { pub struct Record " + decl + " } "
               "pub fn f(x:secret::Record){alaya::proof!(x." + field + " == 0, {auto()});}",
               "check", reject="private proof field")
    driver(root, "pub struct S { x:i32 } pub fn f(s:S){alaya::proof!(s.0==0,{auto()});}",
           "check", reject="unknown proof field")
    driver(root, "pub fn f(){alaya::proof!(1,{auto()});}",
           "check", reject="expected a boolean proof claim")
    driver(root, "pub fn f(b:bool){alaya::proof!(b+1==2,{auto()});}",
           "check", reject="expected an integer proof operand")
    driver(root, "pub fn f(x:u8){alaya::proof!(x<=x,{Int::le_refl(7)});}",
           "check", reject="target mismatch")
    driver(root, "pub fn f(x:&mut u8){let y=&mut *x; alaya::proof!(*x<=255,{auto()}); *y=0;}",
           "check", reject="suspended place")
    driver(root, "pub fn f(x:&mut u8){let y=&mut *x; *y=5; *x=0; alaya::proof!(*y==0,{auto()});}",
           "check", reject="no live loan")
    driver(root, "pub fn f(x:u8)->u8{let y=x; let x=0u8; alaya::proof!(x==y,{auto()}); x}",
           "check", reject="could not discharge its VC")
    driver(root, "#[alaya::requires(x<5)] fn limited(x:u8){} pub fn f(x:u8){limited(x)}",
           "check", reject="consumer::f")
    print("Checked unannotated Rust, proof points, permission replay and stale-artifact controls")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="svr-integration-") as d:
        exercise(Path(d))
