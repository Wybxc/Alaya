"""Test public program verification in an unrelated, unregistered Cargo project."""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from tests.support.replay import CHECK, ROOT, require, run


def replay_contracts(root, data, index):
    entry = root / "Replay.lean"
    entry.write_text("""import Svr.Verification.Check
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
#alaya_program "program.json"
#check checked.«downstream::maximum».valid
#check checked.«downstream::three».cfg
#check checked.«downstream::three».framed
#check checked.«downstream::three».total
#check checked.«downstream::three».implements
#check checked.«downstream::three».implementsBytes
#guard checked.«downstream::three».runBytes 1024
  [.plain 248,.plain 255,.plain 255,.plain 255,.plain 12,.plain 0,.plain 0,.plain 0,
   .plain 3,.plain 0,.plain 0,.plain 0] == .returned [.plain 12,.plain 0,.plain 0,.plain 0]
#guard checked.«downstream::three».runBytes 1024 [.poison] == .fault
#guard (match checked.«downstream::three».run 1024 (Svr.Semantics.ofFields [-8,12,3]) with
    | .returned out => some (out 0)
    | _ => none) == some 12
""")
    def replay(reject=None):
        (root / "program.json").write_text(json.dumps(data))
        p = subprocess.run(["lake", "env", "lean", str(entry)], cwd=ROOT,
                           capture_output=True, text=True, timeout=180)
        msg = p.stdout + p.stderr
        if reject:
            require(p.returncode and reject in msg, msg[-1000:])
        else:
            require(p.returncode == 0 and "three».implements" in msg, msg[-1000:])

    replay()
    # Keep the promised predicate intact and replace only the implementation.
    f = data["functions"][index]
    def place(i):
        return {"local": i, "projection": []}

    f["body"]["blocks"] = [{"statements": [["assign", place(0), [["read", place(1)]]]],
                            "terminator": ["return"]}]
    replay("contract verification failed for downstream::maximum")
    f["body"]["blocks"] = [
        {"statements": [], "terminator": ["call", index, [["read", place(1)], ["read", place(2)]], place(0), 1]},
        {"statements": [], "terminator": ["return"]}]
    replay("unknown, recursive or forward call")
    f["requires"] = [["slot", 2]]
    replay("invalid operand")


def package(root, folder, name, text, deps=""):
    base = (root / "Cargo.toml").read_text().replace("[workspace]", "")
    path = root / folder
    (path / "src").mkdir(parents=True)
    (path / "Cargo.toml").write_text(base.replace('"downstream"', json.dumps(name)) + deps)
    source = path / "src/lib.rs"
    source.write_text(text)
    return source


def diagnostic(proc, reason, source, ident):
    events = list(map(json.loads, proc.stdout.splitlines()))
    require([e for e in events if e["reason"] == "build-finished"] ==
            [{"reason": "build-finished", "success": False}], events[-2:])
    [event] = [e for e in events if e["reason"] == "compiler-message"
               and reason in e["message"]["message"]]
    [site] = event["message"]["spans"]
    require(Path(event["manifest_path"]).samefile(source.parents[1] / "Cargo.toml"), event)
    require(site["is_primary"] and Path(site["file_name"]).samefile(source) and
            source.read_bytes()[site["byte_start"]:site["byte_end"]] == ident, site)


def published_program(output, out, kind):
    artifacts = [Path(e["filename"]) for e in map(json.loads, output.splitlines())
                 if e["reason"] == "alaya-artifact"]
    path = out / f"alaya/contracts/downstream/{kind}.json"
    require(artifacts == [path], artifacts)
    return path


def workspace_calls(root, out, check):
    # A Cargo rename, a Rust alias and a shared leaf in a diamond. A loop
    # elsewhere in the dependency must not block this client's migration.
    library = (ROOT / "examples/getting-started/src/lib.rs").read_text()
    library += """
#[alaya::ensures(result == x)]
pub fn spin(x:i32)->i32 { let mut n=x; while n<0 {n+=1;} n }
"""
    source = package(root, "numbers", "extrema", library)
    client = (ROOT / "examples/getting-started/examples/peak.rs").read_text().split("fn main()")[0]
    with (root / "Cargo.toml").open("a") as f:
        f.write('pure = { package = "extrema", path = "numbers" }\n')
    args = ("build", "-p", "downstream", "--message-format=json", "--no-search")
    res = check(client, *args)
    path = published_program(res.stdout, out, "lib")
    published = path.read_bytes()
    names = [item["name"] for item in json.loads(published)["functions"]]
    require(names == ["extrema::maximum", "extrema::three", "downstream::peak"], names)

    # The implementation still returns the maximum, but the weaker
    # public guarantee no longer justifies the bound on samples.2.
    source.write_text(library.replace(" && result >= c", ""))
    reason = "contract verification failed for downstream::peak"
    diagnostic(check(client, *args, reject=reason), reason, root / "src/lib.rs", b"peak")

    # The same declaration on a changed body must fail at the provider.
    source.write_text(library.replace("else { b }", "else { a }", 1))
    reason = "contract verification failed for extrema::maximum"
    diagnostic(check(client, *args, reject=reason), reason, source, b"maximum")
    require(path.read_bytes() == published, "failed dependency replaced the client's proof")
    # The loop terminates, but its claim is false for negative inputs.
    source.write_text(library)
    check(client, "-p", "extrema", reject="contract verification failed for extrema::spin")
    source.write_text(library + "\npub fn opaque(a:i32,b:i32)->i32 { maximum(a,b) }\n")
    check(client.replace("maximum as higher", "opaque as higher"), *args,
          reject="contract verification failed for downstream::peak")


def call_provider(root, out, check):
    # A different crate exports the function and a user-defined proof
    # shorthand. Resolution must follow both Rust and Cargo renaming.
    provider = """
#[alaya::requires(*x < u8::MAX)]
#[alaya::ensures(*x == old(*x) + 1)]
pub fn inc(x: &mut u8) {
    *x += 1;
}
#[macro_export]
macro_rules! frame_left {
    ($op:ident, $pair:ident) => {
        alaya::proof! {
            let (left, right) = resources($pair.0, $pair.1);
            let new = apply_spec($op, left);
            frame()
        }
    };
}
"""
    source = package(root, "counterlib", "cells", provider)
    with (root / "Cargo.toml").open("a") as f:
        f.write('counter = { package = "cells", path = "counterlib" }\n')
    client = """use counter::inc as advance;
#[alaya::requires(pair.0 < u8::MAX)]
#[alaya::ensures(pair.0 == old(pair.0) + 1 && result == old(pair.1))]
pub fn bump_left(pair: &mut (u8, u8)) -> u8 {
    counter::frame_left!(advance, pair);
    advance(&mut pair.0);
    pair.1
}
"""
    args = ("build", "--release", "--lib", "--no-search", "--deny-unverified")
    check(client, *args)
    path = out / "alaya/contracts/downstream/lib.json"
    saved = path.read_bytes()
    data = json.loads(saved)
    callee, caller = data["functions"]
    require(callee["name"] == "cells::inc" and caller["name"] == "downstream::bump_left", data)
    require(caller["proofs"][0][0] == "apply_spec", caller["proofs"])
    source.write_text(provider.replace("*x += 1;", "*x = 0;"))
    check(client, *args, reject="contract verification failed for cells::inc")
    source.write_text(provider.replace("#[alaya::ensures(*x == old(*x) + 1)]", ""))
    check(client, *args, reject="contract verification failed for downstream::bump_left")
    require(path.read_bytes() == saved, "failed provider replaced the checked call")
    print("Checked a downstream proof macro on a renamed workspace call", flush=True)


def use_proofs(root, out, check):
    # Resolve both a Cargo dependency rename and a Rust module alias. This
    # client has no published inputs on a fresh run.
    example = (ROOT / "examples/getting-started/examples/scaled.rs").read_text()
    library, marker, tail = example.partition("#[alaya::requires")
    body = marker + tail
    client = ("use theory::algebra as rules;" + body.split("fn main()")[0]
              .replace("algebra::", "rules::"))
    name = "contract verification failed for downstream::scaled"
    check(body.split("fn main()")[0].replace(
        "#[alaya::using(algebra::drop_zero(x, y, scale))]", ""), reject=name)

    source = package(root, "theory", "lemmas", library)
    manifest = root / "Cargo.toml"
    with manifest.open("a") as f:
        f.write('theory = { package = "lemmas", path = "theory" }\n')
    check(client, "build", "--workspace", "--no-search", "--deny-unverified")
    proof = out / "alaya/interfaces/lemmas/algebra.json"
    contract = out / "alaya/contracts/downstream/lib.json"
    published = proof.read_bytes()
    saved = json.loads(contract.read_text())
    require(saved["libraries"] == [["lemmas::algebra", json.loads(published)]],
            "program did not include the selected proof module")
    require(saved["functions"][0]["using"][0][0] == "lemmas::algebra",
            "proof reference did not use rustc identity")

    # The implication must hold on the actual execution path. The proof
    # alone cannot justify the shortcut when y is one.
    check(client.replace("if y == 0", "if y == 1"), "-p", "downstream", reject=name)
    source.write_text(library.replace("pub fn drop_zero", "fn drop_zero"))
    check(client, "-p", "downstream", "--no-search", reject="does not export drop_zero")
    # --keep-going must not let the program fall back to a stale interface.
    source.write_text(library.replace("by zero;", "by Int::add_zero();"))
    res = check(client, "build", "--workspace", "--keep-going", "--no-search",
                reject="depends on failed interface")
    require("Verified contract of downstream::scaled" not in res.stderr, res.stderr)
    require(proof.read_bytes() == published, "failed proof replaced a published interface")

    # This time the callee uses a new proof internally. Checking just the
    # caller must find the edited proof and leave the old public files alone.
    source.write_text(example.split("fn main()")[0].replace("drop_zero", "drop_zero_now"))
    wrapper = body.split("fn main()")[0].replace(
        "#[alaya::using(algebra::drop_zero(x, y, scale))]", "").replace(
        "if y == 0 { x * scale } else { (x + y) * scale }", "theory::scaled(x, y, scale)")
    check(wrapper, "build", "-p", "downstream", "--no-search")
    reached = json.loads(contract.read_text())
    require([f["name"] for f in reached["functions"]] ==
            ["lemmas::scaled", "downstream::scaled"], "missing provider body")
    require(reached["functions"][0]["using"][0][1] == "drop_zero_now" and
            proof.read_bytes() == published, "stale or unexpectedly published dependency proof")

    # A module hidden by cfg cannot be supplied by a stale target file.
    # An explicitly selected archive remains usable independently. The
    # focused command must not lower an unrelated annotated Rust loop.
    source.write_text(library.replace("#[alaya::module]", "#[cfg(any())] #[alaya::module]"))
    with manifest.open("a") as f:
        f.write('[package.metadata.alaya.logic.modules.reuse.imports]\n'
                'algebra = { crate = "lemmas" }\n')
    reuse = """#[alaya::module]
pub mod reuse {
    pub fn reverse(x: Int, y: Int, scale: Int, zero: proof!(y == 0))
        -> proof!(x * scale == (x + y) * scale) {
        algebra::drop_zero(x, y, scale, zero).symm()
    }
}
#[alaya::ensures(result == 1)]
fn unrelated() -> i32 { loop {} }
"""
    focus = ("-p", "downstream", "--module", "reuse", "--no-search")
    check(reuse, *focus, reject="missing active workspace proof")

    # The proof module and the function both replay the same broken
    # private helper. Report it once and retain the independent failure.
    source.write_text(library.replace("pub mod algebra {", """pub mod algebra {
    fn hidden(x: Int) -> proof!(x == x + 1) { auto() }"""))
    combined = client + reuse.split("#[alaya::ensures")[0] + """
#[alaya::module]
pub mod other {
    fn bad(x: Int) -> proof!(x == x + 1) { auto() }
}
"""
    res = check(combined, "-p", "downstream", "--no-search", "--keep-going",
                "--message-format=json", reject="algebra::hidden")
    diagnostic(res, "algebra::hidden", source, b"auto")
    diagnostic(res, "other::bad", root / "src/lib.rs", b"auto")
    require("Verified contract of downstream::scaled" not in res.stderr, res.stderr)

    # The conclusion is true, but the supplied evidence proves something
    # else. The error must point to the provider even in a focused check.
    source.write_text(library.replace("pub mod algebra {", """pub mod algebra {
    fn invalid(x: Int, y: Int, h: proof!(x == y)) -> proof!(x == x) { h }"""))
    res = check(reuse, *focus, "--message-format=json", reject="algebra::invalid")
    diagnostic(res, "algebra::invalid", source, b"h")
    (root / "snapshot.json").write_bytes(published)
    manifest.write_text(manifest.read_text().replace('{ crate = "lemmas" }', '"snapshot.json"'))
    check(reuse, *focus)


def model_projection(root, out, check):
    # The consumer cannot read the representation. Its proof uses only
    # the selected model and the public contract of the increment.
    text = (ROOT / "examples/getting-started/examples/counter.rs").read_text().split("fn main()")[0]
    provider, marker, twice = text.rpartition("#[alaya::requires")
    source = package(root, "storage", "counters", provider)
    with (root / "Cargo.toml").open("a") as f:
        f.write('storage = { package = "counters", path = "storage" }\n')
    client = "use storage::{Counter, tick};\n" + marker + twice
    args = ("build", "-p", "downstream", "--no-search", "--release")
    res = check(client, *args, "--message-format=json")
    artifact = json.loads(published_program(res.stdout, out, "lib").read_text())
    require([f["name"] for f in artifact["functions"]] ==
            ["counters::tick", "downstream::twice"], "missing modeled call")
    source.write_text(provider.replace("#[alaya::requires(n.model() < i32::MAX.model())]", ""))
    reason = "contract verification failed for counters::tick"
    res = check(client, *args, "--message-format=json", reject=reason)
    diagnostic(res, reason, source, b"tick")

    # Keep the sort and method spelling. Neither an incorrect projection
    # nor an inherent method with the right return type supplies a model.
    source.write_text(provider.replace("self.0.model()", "int(self)"))
    check(client, *args, reject="Model::VIEW does not match")
    source.write_text(provider + "\nimpl Counter { pub fn model(&self) -> i128 { 0 } }\n")
    check(client, *args, reject="expected the ghost Model projection")

    # Both fields have index zero, but reading the second one would
    # execute user code. Its index cannot stand for the original slot.
    source.write_text(provider)
    check("""pub struct Direct { raw: i32 }
pub struct Indirect { shadow: i32 }
impl std::ops::Deref for Direct {
    type Target = Indirect;
    fn deref(&self) -> &Indirect { &Indirect { shadow: 0 } }
}
#[alaya::ensures(result == x.shadow)]
pub fn read(x: Direct) -> i32 { x.raw }
""", reject="contract fields cannot use implicit dereferencing")


def predicates(root, out, check):
    # A library of predicates alone has no theorem or MIR export. Follow
    # the resolved factory through both a Cargo rename and a Rust alias.
    definitions = """#[alaya::logic]
pub fn below(x: Int, top: Int) -> Prop { x <= top }

#[alaya::logic(definitions(below))]
pub fn bounded(x: Int, y: Int, top: Int) -> Prop {
    below(x, top) && below(y, top)
}
"""
    source = package(root, "bounds", "predicates", definitions)
    with (root / "Cargo.toml").open("a") as f:
        f.write('math = { package = "predicates", path = "bounds" }\n')
    local = "#[alaya::logic] fn covers(a: Int, x: Int) -> Prop { a <= x }"
    client = local + """
use math::bounded as within;
#[alaya::requires(within(a, b, _top))]
#[alaya::ensures(math::below(result, _top))]
#[alaya::ensures(covers(a, result))]
pub fn take(a: i16, b: i16, _top: i16) -> i16 {
    if a >= b { a } else { b }
}
"""
    args = ("-p", "downstream", "--no-search")
    # A changed local item hash in a test harness is harmless. A changed
    # definition in that same harness has to be checked separately.
    check(client, "build", *args, "--all-targets")
    split = "#[cfg(not(test))]\n" + local + "\n#[cfg(test)]\n" + local.replace("<=", "<")
    failure = "contract verification failed for downstream::take"
    check(client.replace(local, split), *args, "--all-targets", reject=failure)
    data = json.loads((out / "alaya/contracts/downstream/lib.json").read_text())
    # The statement loses its meaning if an earlier definition is removed.
    del data["functions"][0]["requires"][0][1][0]
    path = root / "changed.json"
    path.write_text(json.dumps(data))
    run("lake", "env", CHECK, "check-program", path, reject="invalid predicate predicates.bounded")
    source.write_text(definitions.replace("below(x, top) && ", ""))
    check(client, *args, reject=failure)
    # Matching the descriptor's Rust function type alone is insufficient.
    source.write_text(definitions.replace("#[alaya::logic(definitions(below))]",
        "pub fn imitation() -> alaya::Result<alaya::Definition> { panic!() }\n"
        "#[alaya::logic(definitions(below))]"))
    check(client.replace("bounded as", "imitation as"), *args,
          reject="predicates::imitation needs a #[logic] definition")


def associated_laws(root, out, check):
    # Compile the declaration, implementation and use as separate crates.
    example = (ROOT / "examples/getting-started/examples/ordered.rs").read_text()
    interface, remainder = example.split("pub struct Descending;")
    proof, client = remainder.split("#[alaya::requires", 1)
    api = interface.replace("{Int, Prop}", "Prop")
    provider = ("use alaya::spec::math::{Int, Prop};\n"
                "use order_api::Ordered as Order;\npub struct Descending;" +
                proof.replace("impl Ordered", "impl Order"))
    client = ("use order_api::Ordered;\nuse provider::Descending;\n"
              "#[alaya::requires" + client.split("fn main()")[0])
    manifest = root / "Cargo.toml"
    dependency = 'order-api = { path = "../api" }\n'
    package(root, "api", "order-api", api)
    ascending = provider.replace("b <= a", "a <= b").replace("yz, xy", "xy, yz")
    both = provider + ascending[ascending.index("pub struct "):].replace("Descending", "Ascending")
    source = package(root, "provider", "provider", both, dependency)
    with manifest.open("a") as f:
        f.write(dependency.replace("../api", "api"))
        f.write('provider = { path = "provider" }\n')
    # Both models expose Self.le. They must remain distinct even inside
    # one postcondition on a nested pair of boolean and integer fields.
    classify = """
#[alaya::ensures(result == ((<Descending as Ordered>::le(a, b), a),
                     <provider::Ascending as Ordered>::le(a, b)))]
pub fn classify(a: i32, b: i32) -> ((bool, i32), bool) {
    ((a >= b, a), a <= b)
}
"""
    check(client + classify, "build", "--workspace", "--no-search", "--deny-unverified")
    data = json.loads((out / "alaya/contracts/downstream/lib.json").read_text())
    [span] = [f for f in data["functions"] if f["name"] == "downstream::span"]
    owner, law, _, required = span["using"][0]
    require(owner == "provider::Descending::Ordered" and law == required["id"] == "transitive",
            "lost rustc trait identity")
    # The same rustc-selected definition must govern both preconditions
    # and postconditions. Its mathematical arity and sorts are checked
    # even though the Rust operands are machine integers.
    predicate = "::le(keys.0, keys.1)"
    check(client.replace(predicate, "::le(keys.0)"), "-p", "downstream",
          reject="Self.le expects 2 arguments")
    check(client.replace(predicate, "::le(keys.0, true)"), "-p", "downstream",
          reject="expected integer arguments")
    failure = "contract verification failed for downstream::span"
    check(client.replace("::le(keys.0, result)", "::le(result, keys.0)"),
          "-p", "downstream", "--no-search", reject=failure)
    # A focused check follows the new order in Cargo but does not replace
    # the provider's published interface. Its old valid proof cannot be
    # substituted for the newly selected implementation on replay.
    published = out / "alaya/interfaces/provider/Descending/Ordered.json"
    original = published.read_bytes()
    source.write_text(ascending)
    check(client, "-p", "downstream", "--no-search", reject=failure)
    ascending_client = (client.replace(predicate, "::le(keys.1, keys.0)")
                       .replace("::le(keys.1, keys.2)", "::le(keys.2, keys.1)")
                       .replace("::le(keys.0, result)", "::le(result, keys.0)")
                       .replace("keys.0, keys.1, keys.2", "keys.2, keys.1, keys.0"))
    check(ascending_client, "build", "-p", "downstream", "--no-search")
    current = json.loads((out / "alaya/contracts/downstream/lib.json").read_text())
    require(published.read_bytes() == original, "implicit proof provider was published")
    path = root / "changed.json"
    path.write_text(json.dumps(dict(current, libraries=data["libraries"])))
    run("lake", "env", CHECK, "check-program", path,
        reject="does not match the selected trait implementation")
    # A malformed predicate must be rejected even when other clauses
    # alone suffice to verify the Rust function.
    malformed = deepcopy(current)
    malformed["functions"][0]["ensures"][-1][1][-1]["body"] = ["var", 42]
    path.write_text(json.dumps(malformed))
    run("lake", "env", CHECK, "check-program", path, reject="invalid predicate Self.le")

    # Ascending transitivity is a direct application of a standard rule.
    # Granting the independent goal its own alias, or altering the trait's
    # actual premise list, must fail even with a valid proof in the book.
    for required, reason in [(None, "direct goal alias"), ([], "wrong type for associated law")]:
        archive = deepcopy(current["libraries"][0][1])
        entry = archive["modules"][-1]
        if required is None:
            entry["implements"] = None
        else:
            entry["implements"][0]["requires"] = required
        path.write_text(json.dumps(archive))
        run("lake", "env", CHECK, "plan-archive", path, reject=reason)

    # Proving reflexivity is insufficient even though Lean accepts that claim.
    source.write_text(provider.replace("Self::le(x, z)", "Self::le(x, x)")
                      .replace("Int::le_trans(yz, xy)", "Int::le_refl(x)"))
    why = "implementation does not match associated law Ordered::transitive"
    res = check(client, "-p", "provider", "--message-format=json", reject=why)
    diagnostic(res, why, source, b"transitive")


def project(root, target="pure-controls"):
    # Use the actual Cargo plugin lookup. A user project needs no Lake files.
    out = ROOT / "target" / target
    env = dict(os.environ, PATH=str(ROOT / "target/debug") + os.pathsep + os.environ["PATH"],
               CARGO_TARGET_DIR=str(out), CARGO_NET_OFFLINE="true")
    for key in ("DYLD_LIBRARY_PATH", "LD_LIBRARY_PATH"):
        env.pop(key, None)
    (root / "src").mkdir()
    (root / "Cargo.toml").write_text(f"""[workspace]
[package]
name = "downstream"
version = "0.0.0"
edition = "2024"
[dependencies]
alaya = {{path = {json.dumps(str(ROOT / 'crates/alaya'))}}}
""")
    for name in ("Cargo.lock", "rust-toolchain.toml"):
        shutil.copyfile(ROOT / name, root / name)
    return out, env


def build_program(root, out, env, release):
    profile = ["--release"] if release else []
    output = run("cargo", "alaya", "build", "--lib", *profile, "--no-search", "--deny-unverified",
                 "--message-format=json", cwd=root, env=env)
    published = published_program(output, out, "lib")
    # Both profiles publish to the same target. Keep each complete artifact.
    return shutil.copyfile(published, root / ("release.json" if release else "debug.json"))


def run_release(root, env):
    expected = root / "rust.bin"
    with expected.open("wb") as f:
        subprocess.run(["cargo", "run", "--locked", "--release", "--quiet"],
                       cwd=root, env=env, stdout=f, check=True, timeout=300)
    return expected


def differential(root, out, env):
    tests = ROOT / "tests/differential/programs"
    # Verify the implementation as a library. The driver streams results
    # through std::io and intentionally stays outside the finite language.
    source = (tests / "dispatch.rs").read_text()
    library, driver = source.split("fn main()")
    (root / "src/lib.rs").write_text(library.replace("use std::io::Write;", "")
                                    .replace("    value: i8,", "    pub value: i8,"))
    (root / "src/main.rs").write_text("use downstream::{Mode, choose};\nuse std::io::Write;\nfn main()" + driver)
    program = build_program(root, out, env, release=True)
    expected = run_release(root, env)
    print(run("lake", "-d", "tests", "exe", "compare-dispatch", program, expected).strip())


def arithmetic_differential(root, out, env):
    source = (ROOT / "tests/differential/programs/arithmetic.rs").read_text()
    library, driver = source.split("fn main()")
    (root / "src/lib.rs").write_text(library)
    (root / "src/main.rs").write_text("use downstream::*;\nfn main()" + driver)
    debug = build_program(root, out, env, release=False)
    release = build_program(root, out, env, release=True)
    expected = run_release(root, env)
    print(run("lake", "-d", "tests", "exe", "compare-arithmetic", debug, release, expected).strip())


def borrowing_differential(root, out, env):
    tests = ROOT / "tests/differential/programs"
    (root / "src/main.rs").write_text((tests / "borrow.rs").read_text())
    manifest = root / "Cargo.toml"
    owner = json.dumps(str(ROOT / "examples/borrowing"))
    with manifest.open("a") as f:
        f.write(f'borrowing = {{path = {owner}}}\n')
    program = ROOT / "examples/target/alaya/contracts/borrowing/lib.json"
    for raw in (False, True):
        run("cargo", "alaya", "build", "--manifest-path", "examples/Cargo.toml", "-p", "borrowing", "--lib", "--release",
            "--deny-unverified", "--locked", *(["--features", "raw"] if raw else []))
        expected = root / "borrowing.txt"
        expected.write_text(run("cargo", "run", "--release", "--quiet",
                                *(["--features", "borrowing/raw"] if raw else []), cwd=root, env=env))
        print(run("lake", "-d", "tests", "exe", "compare-borrow", program, expected).strip())


def call_proofs(root, out, check):
    source = (ROOT / "examples/proof-mode/examples/fields.rs").read_text().split("fn main()")[0]
    path = out / "alaya/contracts/downstream/lib.json"
    options = ["build", "--lib", "--no-search", "--deny-unverified"]
    for profile in [[], ["--release"]]:
        check(source, *options, *profile)
        data = json.loads(path.read_bytes())
        by_name = {f["name"].split("::")[-1]: f for f in data["functions"]}
        first, second = [by_name[n]["proofs"][0] for n in ("bump_left", "ends")]
        require(first[0] == "apply_spec" and first[6:] == [[1], [2, 0]], first)
        require(second[0] == "apply_spec" and second[6:] == [[2, 0], [4, 1, 3]], second)

    # Install exactly what Cargo published, including the application site.
    # Check both the call to the selected provider and its spatial frame rule.
    (root / "fields.json").write_bytes(path.read_bytes())
    audit = root / "FieldAudit.lean"
    audit.write_text("""import Svr.Verification.Check
import Svr.DependencyAudit
open Svr.Logic.Spatial
set_option maxHeartbeats 100000000
set_option maxRecDepth 16384
#alaya_program "fields.json"
run_meta do
  Svr.DependencyAudit.check [``checked.«downstream::bump_left».total]
    [``checked.«downstream::inc».provides, ``Svr.Logic.TypedStatement.call,
     ``Partition.frame, ``Triple.frame, ``Exposable.expose, ``Exposable.collect] []
  Alaya.Language.audit [``checked.«downstream::bump_left».total, ``checked.«downstream::ends».total]
""")
    run("lake", "env", "lean", audit)

    # An unchanged body, pure postcondition and cached plan cannot compensate
    # for forged ownership inputs, stale outputs or targeting another slot.
    altered = root / "altered-call.json"
    for index, value, reason in [
        (4, 7, "selected a different callee"),
        (5, [first[5][0]] * 2, "aliased fields"),
        (6, [0], "do not match the lent fields"),
        (6, [1, 1], "distinct spatial inputs"),
        (7, [1, 0], "fresh result"),
        (7, [2, 2], "fresh result"),
    ]:
        saved = first[index]
        first[index] = value
        altered.write_text(json.dumps(data))
        first[index] = saved
        run("lake", "env", CHECK, "check-program", altered, reject=reason)

    # The compiler resolves aliases in the successful case above. A matching
    # spelling in another module must still denote the same function item.
    same_name = "mod other { pub fn inc(_: &mut u8) {} }\n"
    check(source.replace(
        "apply_spec(inc,", "apply_spec(other::inc,") + same_name, *options,
        reject="selected a different callee")
    for old, new, reason in [
        ("apply_spec(inc, cell);\n        frame(updated, other)",
         "apply_spec(inc, other);\n        frame(updated, cell)", "do not match the lent fields"),
        ("exchange, c, a", "exchange, a, c", "do not match the lent fields"),
        ("frame(updated, other)", "frame(cell, other)", "already consumed"),
        ("frame(updated, other)", "frame(updated)", "unrestored"),
        ("frame(updated, other)", "_", "frame all returned and retained"),
        ("resources(pair.1, pair.0)", "resources(pair.0, pair.0)", "aliased fields"),
        ("inc(&mut pair.0);", "pair.1 = 0; inc(&mut pair.0);", "intervening statement"),
        ("pair.0 < 255", "pair.0 == 0", "contract verification failed for downstream::bump_left"),
        ("    pair.1\n}", "    pair.0\n}", "contract verification failed for downstream::bump_left"),
    ]:
        require(old in source, old)
        check(source.replace(old, new, 1), *options, reject=reason)
    require(json.loads(path.read_bytes()) == data, "failure replaced a verified program")
    print("Checked call proofs, source identity, ownership replay and the resumed suffix", flush=True)


def loops(root, out, check):
    source = (ROOT / "tests/differential/programs/loops.rs").read_text()
    path = out / "alaya/contracts/downstream/lib.json"
    for profile in [[], ["--release"]]:
        check(source, "build", "--lib", "--no-search", "--deny-unverified", *profile)
        data = json.loads(path.read_bytes())
        require(len(data["functions"]) == 7, data["functions"])
        for f in data["functions"]:
            plan = f["evidence"]["plan"]
            backs = [row for i, row in enumerate(plan) if any(j >= i for j in row[3])]
            require(backs, f["name"])
            if f["name"].endswith("::nested"):
                require(len(backs) >= 2, plan)

    # The checked implementation must still agree with the recorded back edge.
    f = data["functions"][0]
    plan = f["evidence"]["plan"]
    back = next(row for i, row in enumerate(plan) if any(j >= i for j in row[3]))
    back[3] = []
    altered = root / "altered-loop.json"
    altered.write_text(json.dumps(data))
    run("lake", "env", CHECK, "check-program", altered, reject="stale or altered CFG plan")

    # One branch decreases, the other gets stuck at 1. The sampled path
    # is insufficient to discharge the second induction hypothesis.
    stalls = """#[alaya::ensures(result == 0)]
pub fn stalls(mut n: u8) -> u8 {
    while n != 0 {
        n -= 1;
        if n == 0 { n = 1; }
    }
    n
}
"""
    check(stalls, "build", "--release", "--no-search", "--deny-unverified")
    check("#[alaya::total]\n" + stalls, "build", "--release", "--no-search",
          reject="total correctness required")
    # A true initial claim still has to be proved after an iteration.
    transfer = source[source.rindex("#[alaya::ensures"):]
    check(transfer.replace("assert!(a + b", "assert!(a == 0, auto()); assert!(a + b"),
          "--release", "--no-search", reject="contract verification failed for downstream::transfer")
    print("Verified loop invariants and termination in debug and release", flush=True)


def annotated_loops(root, out, check):
    source = Path(__file__).with_name("annotated_loops.rs").read_text()
    options = ["build", "--lib", "--deny-unverified", "--no-search"]
    path = out / "alaya/contracts/downstream/lib.json"
    for profile in [[], ["--release"]]:
        check(source, *options, *profile)
        saved = path.read_bytes()
        rows = {f["name"].split("::")[-1]: f for f in json.loads(saved)["functions"]}
        for name, count in [("drain", 1), ("move_units", 2), ("finish", 1), ("nested", 2), ("both", 1)]:
            invs = [a for p in rows[name]["proofs"] for _, a in p[3] if a[0] == "invariant"]
            require(len(invs) == count, (name, invs))

    # No loop iterations are needed to falsify this first invariant. The
    # second holds at entry but fails immediately after the first write.
    for body, reason in [
        ("""#[alaya::requires(*n == 0)] pub fn zero(n: &mut u8) {
            #[alaya::invariant(points_to(*n, 1))] while *n > 0 { *n -= 1; }
        }""", "contract verification failed for downstream::zero"),
        ("""#[alaya::requires(*n == 2)] pub fn changed(n: &mut u8) {
            #[alaya::invariant(points_to(*n, 2))] while *n > 0 { *n -= 1; }
        }""", "contract verification failed for downstream::changed"),
        ("""#[alaya::ensures(*n == 0)] pub fn stuck(n: &mut u8) {
            #[alaya::invariant(own(*n))] #[alaya::decreases(1)] while *n > 0 { *n -= 1; }
        }""", "contract verification failed for downstream::stuck"),
        ("""#[alaya::ensures(some_of(|v| sep(points_to(*x, v), pure(old(v) == 0))))]
            pub fn stale(x: &mut u8) {}""", "a bound value is unavailable in old(...)"),
        ("""pub fn select(x: u8) {
            alaya::proof!(some_of(|v| sep(points_to(x, v), own(v))), auto());
        }""", "a bound value cannot select a field"),
        ("""pub fn guess(x: u8) {
            alaya::proof!(some_of(|v| sep(points_to(x, v), pure(v == 5))), auto());
        }""", "contract verification failed for downstream::guess"),
        ("pub fn dup(x: u8) { alaya::proof!(sep(own(x), own(x)), auto()); }",
         "overlap on the same field"),
        ("pub fn lie(x: u8) { alaya::proof!(points_to(x, 9), auto()); }",
         "contract verification failed for downstream::lie"),
        ("pub fn no_loop(x: u8) { alaya::proof!{invariant!(own(x));} }",
         "does not mark a loop header"),
        ("#[alaya::requires(own(x))] pub fn value(x:u8) {}", "nonempty borrowed fields"),
        ("#[alaya::ensures(own(result))] pub fn result() -> u8 {0}", "returned owner fields"),
        ("#[alaya::requires(either(own(*a),own(*b)))] pub fn change(a:&mut u8,b:&mut u8) {}",
         "same footprint"),
        ("#[alaya::requires(own(*a))] #[alaya::requires(own(*a))] pub fn alias(a:&mut u8) {}",
         "overlap on the same field"),
    ]:
        check(body, *options, "--release", reject=reason)
    require(path.read_bytes() == saved, "an invalid assertion replaced the last checked program")
    print("Checked loop attributes, spatial cuts, bound values, disjointness and zero-trip entry", flush=True)


def exercise(root, out, env):
    source = root / "src/lib.rs"

    def check(text, *args, reject=None):
        source.write_text(text)
        proc = subprocess.run(["cargo", "alaya", *args], cwd=root, env=env,
                              capture_output=True, text=True, timeout=300)
        expected = 101 if reject else 0
        if proc.returncode != expected or (reject and reject not in proc.stderr):
            raise AssertionError((args, proc.returncode, reject, proc.stderr[-1400:]))
        if reject:
            print("Rejected", reject, flush=True)
        return proc

    sample = (ROOT / "examples/getting-started/src/lib.rs").read_text()
    single = sample.split("#[alaya::ensures(result >= a &&", 1)[0]
    result = check(single)
    require("Verified contract of downstream::maximum" in result.stderr, result.stderr)
    incorrect = single.replace("else { b }", "else { a }")
    check(incorrect, reject="contract verification failed for downstream::maximum")

    # In release mode rustc can omit overflow checks. The checked IR must
    # still prove every intermediate fits the machine type.
    check(sample, "build", "--release", "--deny-unverified", "--locked")
    path = out / "alaya/contracts/downstream/lib.json"
    published = path.read_bytes()
    data = json.loads(published)
    names = [f["name"].split("::")[-1] for f in data["functions"]]
    require(len(names) == 6 and set(names) ==
            {"maximum", "three", "step", "sorted", "choose", "one_sided"}, names)
    require(names.index("maximum") < names.index("three"), names)
    step = data["functions"][names.index("step")]
    [op] = [s for b in step["body"]["blocks"] for s in b["statements"]
            if s[0] == "arithmetic"]
    require(op[2] == "add" and op[5] is False, op)
    replay_contracts(root, data, names.index("maximum"))
    bad = """
#[alaya::ensures(result == n)]
pub fn overflow(n: u8) -> u8 { let _ignored = n + 1; n }
"""
    check(bad, "build", "--release", reject="contract verification failed for downstream::overflow")
    require(path.read_bytes() == published, "failed build replaced an interface")
    # Disabling a Rust lint cannot turn a wrapped zero into an impossible
    # precondition. The signed minimum is a valid literal with unary minus.
    check("""#![allow(overflowing_literals)]
#[alaya::requires(n >= 256)] #[alaya::ensures(result == n + 1)]
pub fn bad(n: u8) -> u8 { n }
""", reject="contract literal is outside its Rust type's range")
    check("""#[alaya::ensures(result == -128i8)]
pub fn minimum() -> i8 { i8::MIN }
""")

    # Calls are modular, even for a trivial implementation and an ignored result.
    check("""
#[alaya::requires(n < 10)] #[alaya::ensures(result == n)]
fn limited(n: u8) -> u8 { n }
#[alaya::ensures(result == n)]
pub fn caller(n: u8) -> u8 { let _ = limited(n); n }
""", reject="contract verification failed for downstream::caller")

    check("#[alaya::ensures(result == *x)] pub fn read(x:&i32)->i32 { *x }")
    for body, reason in [
        ("fn cycle(x:i32)->i32 { if x == 0 { 0 } else { cycle(x-1) } }", "recursive calls"),
        ("fn read(x:&i32)->i32 { *x }", "contract verification failed for downstream::read"),
        ("fn float(x:f64)->i32 { x as i32 }", "unsupported Rust type"),
        ("#[alaya::requires(result == 0)] fn wrong(x:i32)->i32 { x }", "not available in a precondition"),
    ]:
        check("#[alaya::ensures(result == 0)] " + body, reject=reason)

    call_proofs(root, out, check)
    loops(root, out, check)
    annotated_loops(root, out, check)
    base = (root / "Cargo.toml").read_text()
    for scenario in (workspace_calls, call_provider, model_projection, use_proofs, predicates, associated_laws):
        (root / "Cargo.toml").write_text(base)
        scenario(root, out, check)

    print("Verified pure Rust contracts, modular calls and rejecting cases")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--differential", action="store_true",
                        help="compare a release binary with Lean for its full input domain")
    test = differential if parser.parse_args().differential else exercise
    with tempfile.TemporaryDirectory(prefix="alaya-programs-") as folder:
        root = Path(folder)
        # The differential runner publishes the same package name as
        # the rejection tests and may run at the same time.
        out, env = project(root, "pure-differential" if test == differential else "pure-controls")
        test(root, out, env)
        if test == differential:
            arithmetic_differential(root, out, env)
            borrowing_differential(root, out, env)
