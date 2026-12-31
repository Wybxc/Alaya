"""Check a client before its providers exist, then bind across a Cargo edge."""
import json
import subprocess
import tempfile
from pathlib import Path

from tests.support.replay import ROOT, require, CHECK, run
from tests.support.staging import rust_env

CLIENT = """
#[alaya::requires(n >= 2)]
#[alaya::ensures(result + 2 == n)]
pub fn reduce(
    n: u16,
    #[requires(x > 0)] #[ensures(result + 1 == x)] step: fn(x:u16)->u16,
) -> u16 {
    let call = step;
    call(step(n))
}

#[alaya::requires(n >= 2)]
#[alaya::ensures(result + 2 == n)]
pub fn combine(
    #[requires(v > 0)] #[ensures(result + 1 == v)] second: fn(v:u16)->u16,
    n: u16,
    #[requires(v > 0)] #[ensures(result + 1 == v)] first: fn(v:u16)->u16,
) -> u16 {
    second(first(n))
}
"""

SUPPLIER = """
#[alaya::requires(n > 0)]
#[alaya::ensures(result == n - 1)]
pub fn dec(n:u16)->u16 { n-1 }

#[alaya::requires(n > 1)]
#[alaya::ensures(result == n - 1)]
pub fn restricted(n:u16)->u16 { n-1 }

#[alaya::ensures(result == n)]
pub fn keep(n:u16)->u16 { n }

#[alaya::requires(n >= 2)]
#[alaya::ensures(result == n - 2)]
pub fn close(n:u16)->u16 { dispatch::reduce(n,dec) }

#[alaya::requires(n >= 2)]
#[alaya::ensures(result == n - 2)]
pub fn bind_both(n:u16)->u16 { dispatch::combine(dec,n,dec) }
"""


CALLBACK = """
#[alaya::ensures(result == a && run.0 == b)]
pub fn rotate<F: FnMut(u16) -> u16>(
    a: u16, b: u16,
    #[operation(fn(s: &mut (u16,), x: u16) -> u16)]
    #[ensures(result == old(s.0) && s.0 == x)]
    run: &mut F,
) -> u16 {
    run(a);
    run(b)
}
"""

CLOSURE = """
#[alaya::ensures(result == (x, y))]
pub fn close(x:u16, y:u16) -> (u16, u16) {
    let mut n = 0;
    let mut f = move |v: u16| { let old = n; n = v; old };
    let first = dispatch::rotate(x,y,&mut f);
    (first, f(0))
}
"""


CONVERT = """
#[alaya::ensures(result.0 == old(op.0) && result.1.model() == a.model()
                 && op.0.model() == b.model())]
pub fn convert<T, U, F>(
    a:T, b:T,
    #[operation(fn(s: &mut (u32,), x: u16) -> u32)]
    #[total]
    #[ensures(result == old(s.0) && s.0.model() == x.model())]
    op: &mut F,
) -> (U, U) where F: FnMut(T) -> U {
    (op(a), op(b))
}
"""

WIDEN = """
#[alaya::total]
#[alaya::ensures(result.0 == seed && result.1.model() == x.model())]
pub fn widen(seed:u32, x:u16, y:u16) -> (u32, u32) {
    let mut n = seed;
    let mut next = move |v:u16| { let t = n; n = v as u32; t };
    dispatch::convert(x, y, &mut next)
}
"""


def downstream(root):
    def package(name, deps=""):
        dest = root / name
        (dest / "src").mkdir(parents=True)
        (dest / "Cargo.toml").write_text(f"""[package]
name = "{name}"
version = "0.0.0"
edition = "2024"
[dependencies]
alaya = {{ path = "{ROOT}/crates/alaya" }}
{deps}
""")
        return dest / "src/lib.rs"

    def verify(name, reject=None):
        cmd = [ROOT / "target/debug/cargo-alaya", "build", "--no-search", "--offline",
               "--lib", "--deny-unverified", "-p", name]
        result = subprocess.run(cmd, cwd=root, env=rust_env(), capture_output=True,
                                text=True, timeout=360)
        err = result.stderr
        require("PANIC" not in err and "panicked" not in err and (
            result.returncode == 0 if reject is None else
            result.returncode == 101 and reject in err), (reject, err[-1600:]))
        return err

    def artifact(area, name):
        p = root / f"target/alaya/{area}/{name}/lib.json"
        return json.loads(p.read_text())

    manifest = root / "Cargo.toml"
    manifest.write_text('[workspace]\nresolver="3"\nmembers=["dispatch"]\n')
    client = package("dispatch")
    client.write_text(CLIENT)
    verify("dispatch")
    generic = artifact("clients", "dispatch")
    require(len(generic["clients"]) == 2 and
            {len(x["slots"]) for x in generic["clients"]} == {1, 2}, generic)
    require("identity" not in json.dumps(generic) and "bindings" not in json.dumps(generic),
            "a provider identity escaped into the client")

    client.write_text(CLIENT.replace("n >= 2", "n >= 1"))
    verify("dispatch", "contract verification failed for dispatch::")
    client.write_text(CLIENT.replace("call(step(n))", "call(n)"))
    verify("dispatch", "contract verification failed for dispatch::reduce")
    client.write_text(CLIENT.replace("let call = step;", "let mut call = step; call = step;"))
    verify("dispatch", "a function pointer must have a unique definition")
    client.write_text(CLIENT)

    provider = package("supplier", 'dispatch = { path = "../dispatch" }')
    manifest.write_text('[workspace]\nresolver="3"\nmembers=["dispatch","supplier"]\n')
    provider.write_text(SUPPLIER)
    verify("supplier")
    linked = artifact("clients", "supplier")
    require(generic["clients"] == [c for c in linked["clients"]
                                  if c["name"].startswith("dispatch::")],
            "client inputs changed on linking")
    graph = artifact("contracts", "supplier")
    f = next(f for f in graph["functions"] if f["name"] == "supplier::close")
    [call] = f["imports"]
    [[i, key]] = call["bindings"]
    require(i == 1 and any(item["identity"] == key and item["name"] == "supplier::dec"
                           for item in graph["functions"]), call)
    file = root / "mutation.json"
    call["bindings"][0][1] = next(x["identity"] for x in graph["functions"]
                                    if x["name"] == "supplier::keep")
    file.write_text(json.dumps(graph))
    run("lake", "env", CHECK, "check-program", file, reject="stale or altered CFG")
    f["evidence"] = None
    file.write_text(json.dumps(graph))
    run("lake", "env", CHECK, "check-program", file, reject="operation contract")

    for name in ["restricted", "keep"]:
        provider.write_text(SUPPLIER.replace("reduce(n,dec)", f"reduce(n,{name})"))
        verify("supplier", "operation contract")

    # Require one provider-independent proof, even though the runtime
    # environment changes between both invocations.
    client.write_text(CALLBACK)
    require("dispatch::rotate [WP]" in verify("dispatch"), "unexpected guarantee")
    frozen = artifact("clients", "dispatch")
    provider.write_text(CLOSURE)
    require("supplier::close [WP]" in verify("supplier"), "strengthened a partial promise")
    [reused] = [c for c in artifact("clients", "supplier")["clients"]
                if c["name"] == "dispatch::rotate"]
    require([reused] == frozen["clients"], "binding changed the callback client")
    # A callback can diverge on some inputs. Its two result equations
    # on return must still describe the value and the captured field.
    partial = CLOSURE.replace("let old = n;", "if v == 0 { loop {} } let old = n;")
    partial = partial.replace("f(0)", "f(1)")
    provider.write_text(partial)
    checked = verify("supplier")
    require("supplier::close [WP]" in checked and
            "supplier::close::{closure#0} [WP]" in checked, checked)
    [unchanged] = [c for c in artifact("clients", "supplier")["clients"]
                   if c["name"] == "dispatch::rotate"]
    require([unchanged] == frozen["clients"], "a diverging supplier changed the client")
    provider.write_text(partial.replace("n = v;", "n = 0;"))
    verify("supplier", "operation contract")
    client.write_text("#[alaya::total]\n" + CALLBACK)
    verify("dispatch", "total correctness required")
    client.write_text(CALLBACK.replace("#[operation", "#[total] #[operation"))
    provider.write_text(partial)
    verify("supplier", "operation contract")
    provider.write_text(CLOSURE)
    require("supplier::close [TWP inferred]" in verify("supplier"), "lost a total guarantee")
    provider.write_text(CLOSURE.replace("n = v;", "n = 0;"))
    verify("supplier", "operation contract")
    provider.write_text(CLOSURE.replace("let mut n = 0;", "let mut n = 0; let keep = x;")
                        .replace("n = v;", "n = if v == 0 { keep } else { v };"))
    verify("supplier", "incompatible reference type")

    # This proof is scoped to a particular input/output pair even though
    # Rust can monomorphize the function at many other types.
    client.write_text(CONVERT)
    require("for T = u16, U = u32" in verify("dispatch"), "missing scalar instance")
    provider.write_text(WIDEN)
    verify("supplier")
    provider.write_text(WIDEN.replace("u16", "u8"))
    verify("supplier", "type arguments differ")
    client.write_text(CONVERT.replace("T, U, F", "T, F").replace("U", "T"))
    verify("dispatch", "inconsistent operation type parameters")
    # A scalar instantiation can also be selected without a callback.
    # Type aliases are resolved by rustc. A specialization is not a
    # universal promise to callers with different argument types.
    direct = """
type Element = u32;
#[alaya::specialize(T = Element)]
pub fn pass<T>(x:T) -> T { x }
"""
    client.write_text(direct)
    require("for T = u32" in verify("dispatch"), "missing explicit instantiation")
    provider.write_text("pub fn use_it(x:u32) -> u32 { dispatch::pass(x) }")
    verify("supplier")
    provider.write_text("pub fn use_it(x:u16) -> u16 { dispatch::pass(x) }")
    verify("supplier", "type arguments differ")
    client.write_text(direct.replace("T = Element", "X = Element"))
    verify("dispatch", "unknown type parameter X")
    client.write_text(direct.replace("T = Element", "T = f32"))
    verify("dispatch", "specialization requires an integer or bool type")
    client.write_text(direct.replace("#[alaya", "#[alaya::specialize(T = u32)]\n#[alaya"))
    verify("dispatch", "duplicate or conflicting specialization")
    client.write_text("pub fn truncate(x: u32) -> u16 { x as u16 }")
    verify("dispatch", "integer cast may truncate or change sign")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        downstream(Path(tmp))
    print("Checked independent clients, repeated calls, changed results and operation bindings.")
