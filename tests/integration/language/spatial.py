"""Run an external BI client and check its provider against independent Lean goals."""
from copy import deepcopy
import json
from pathlib import Path
import shutil
import tempfile

from tests.support.replay import ROOT, CHECK, ELAB, require, run
from tests.support.staging import rust_env


def downstream(work):
    (work / "src").mkdir()
    (work / "Cargo.toml").write_text(f'''
[workspace]
[package]
name = "downstream"
version = "0.0.0"
edition = "2024"
[dependencies]
alaya = {{ path = "{ROOT}/crates/alaya" }}
proof-mode = {{ path = "{ROOT}/examples/proof-mode" }}
[package.metadata.alaya.logic]
profile = "bi"
imports.resources = {{ crate = "proof_mode" }}
''')
    # An ordinary downstream macro generates the client, including the
    # application of a generic BI law from another crate.
    (work / "src/lib.rs").write_text("""
macro_rules! forward_with_frame {
    ($module:ident, $name:ident) => {
        #[alaya::module]
        pub mod $module {
            pub fn $name(p:IProp, q:IProp, r:IProp, step:proof!(entails(p,q)))
                -> proof!(entails(sep(r,p), sep(q,r))) {
                let (hr,hp) = intro();
                let result = apply(resources::map_frame(p,q,r,step), (hp,hr));
                exact(result)
            }
        }
    };
}
forward_with_frame!(client, move_one);
""")
    output = run(ROOT / "target/debug/cargo-alaya", "build", "--no-search", "--lib",
                 "--offline", "--message-format=json", "--deny-unverified",
                 cwd=work, env=rust_env())
    [file] = [Path(e["filename"]) for e in map(json.loads, output.splitlines())
              if e["reason"] == "alaya-artifact"]
    archive = json.loads(file.read_text())
    provider, client = archive["modules"]
    require(client["imports"] == ["resources"] and client["program"]["module"] == "client",
            "the independent client must import the spatial module")
    require(all(m["evidence"] is None for m in archive["modules"]), "unexpected search evidence")
    return provider["program"], archive


def controls(work, checker):
    catalog = work / "catalog.json"
    catalog.write_text(run(*checker, "catalog"))
    for script, reason in [
        ("let (x,y) = intro(); frame(x,x)", "selected twice"),
        ("let (x,y) = intro(); let z = apply(step,x); frame(x,y)", "already consumed"),
        ("let (x,y) = intro(); let z = apply(step,y); frame(z,x)", "expected p, selected r"),
        ("let (x,y) = intro(); frame(x)", "cannot frame the goal"),
        ("let (x,y) = intro(); let z = apply(step,x); _", "spatial [z: q, y: r] ⊢ sep(q, r)"),
        ("let (x,y) = intro(); let (a,b) = destruct(x); frame()", "expected sep"),
        ("let (x,y) = intro(); let z = apply(unknown,x); frame()", "named proof"),
        ("let (x,y) = intro(); split(x, exact(y), exact(y))", "already consumed"),
        ("let (x,y) = intro(); let (v,z) = unpack(x); frame()", "some_of hypothesis"),
        ("let (x,y) = intro(); let v = intro_forall(); frame()", "all_of goal"),
        ("let (x,y) = intro(); let fact = learn(x); frame()", "pure assertion"),
    ]:
        source = work / "wrong.rs"
        source.write_text("""#[alaya::module] pub mod negative {
            pub fn f(p:IProp, q:IProp, r:IProp, step: proof!(entails(p,q)))
                -> proof!(entails(sep(p,r),sep(q,r))) { """ + script + " } }")
        run(ELAB, catalog, source, reject=reason)
    source.write_text("""#[alaya::module] pub mod negative {
        pub fn f(p:IProp) -> proof!(entails(either(p,p),p)) {
            let h = intro();
            cases(h, |left| exact(left), |right| exact(left))
        }
    }""")
    run(ELAB, catalog, source, reject="out of scope")

    def negative(params, claim, body, reason):
        source.write_text("#[alaya::module] pub mod negative { pub fn f(" + params +
                          ") -> proof!(" + claim + ") {" + body + "} }")
        run(ELAB, catalog, source, reject=reason)

    # A restoration wand is linear and keyed by the final value.
    params = "field: fn(Int) -> IProp, owner: fn(Int) -> IProp, old: Int, new: Int"
    claim = "entails(sep(field(new), all_of(|v: Int| wand(field(v), owner(v)))), owner(new))"
    negative(params, claim, "let (x, close) = intro(); _",
             "close: all_of(|x0| wand(field(x0), owner(x0)))")
    negative("p:IProp, phi:Prop", "entails(sep(p,pure(phi)),p)",
             "let (hp,hphi) = intro(); let fact = learn(hphi); _", "facts [fact: phi]")
    negative(params, claim, """let (x, close) = intro();
        let wand = specialize(close, old);
        let h = apply(wand, x);
        exact(h)""", "expected sep(wand(field(old), owner(old)), field(old))")
    negative(params, claim, """let (x, close) = intro();
        let a = specialize(close, new);
        let b = specialize(close, old);
        frame()""", "already consumed")
    negative("p:IProp, f:fn(Int)->IProp", "entails(sep(p,some_of(f)),p)",
             "let (hp,ex) = intro(); let (v,hv) = unpack(ex); exact(hp)", "unaccounted")
    negative("p:IProp, phi:Prop", "entails(sep(p,pure(phi)),p)",
             "let (hp,hphi) = intro(); let fact = learn(hphi); exact(hp)", "unaccounted")
    negative("p:IProp, q:IProp", "entails(sep(p,q),p)",
             "let (hp,hq) = intro(); exact(hp)", "unaccounted")
    negative("p:IProp, q:IProp", "entails(sep(p,q),p)",
             "let (hp,()) = intro(); frame()", "spatial names")

    # A user can state an inference of the host logic. Removing that
    # inference still prevents its use, even after successful elaboration.
    source.write_text("""#[alaya::module] pub mod units {
        pub fn remember(phi: Prop)
            -> proof!(entails(pure(phi), sep(pure(phi),pure(phi)))) {
            let original = intro();
            let fact = learn(original);
            let again = embed(fact);
            frame(original, again)
        }
        pub fn reflexive(p:IProp) -> proof!(entails(p,p)) {
            let hp = intro(); exact(hp)
        }
        pub fn clear(p:IProp) -> proof!(entails(sep(emp(),p),p)) {
            let ((),hp) = intro(); exact(hp)
        }
        pub fn add(p:IProp) -> proof!(entails(p,sep(p,emp()))) {
            let hp = intro(); frame(hp)
        }
        pub fn move_empty(p:IProp) -> proof!(entails(sep(emp(),p),sep(p,emp()))) {
            let ((),hp) = intro(); frame()
        }
        pub fn units(p:IProp) -> proof!(entails(p,sep(emp(),sep(p,emp())))) {
            let hp = intro(); split((), frame(), frame())
        }
        pub fn repack<V>(f:fn(V)->IProp) -> proof!(entails(some_of(f),some_of(f))) {
            let h = intro(); let (v,hv) = unpack(h); witness(v,exact(hv))
        }
    }""")
    data = work / "units.json"
    data.write_text(run(ELAB, catalog, source))
    run(*checker, "check", "--no-search", data)
    for rule in ("BI.refl", "BI.remove_unit", "BI.unpack", "BI.learn"):
        run(*checker, "--without", rule, "check", "--no-search", data,
            reject=f"rule {rule} is not allowed")


def main():
    checker = [CHECK, "--profile", "bi"]
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        work = Path(tmp)
        book, archive = downstream(work)
        source = work / "SpatialBook.lean"
        shutil.copyfile(Path(__file__).with_name(source.name), source)
        data = work / "spatial.json"
        data.write_text(json.dumps(book))
        provider = dict(archive, modules=archive["modules"][:1])
        (work / "provider.json").write_text(json.dumps(provider))
        (work / "valid.json").write_text(json.dumps(archive))
        run(*checker, "--without", "BI.mono", "check", "--no-search", data,
            reject="rule BI.mono is not allowed")
        # Keep both interfaces and all statements unchanged. Substitute the
        # reusable step for the frame's identity proof in the dependency.
        forged = deepcopy(archive)
        code = forged["modules"][0]["program"]["programs"][0][2]
        [expr] = code["ret"][2][2]
        require(expr["lets"][-1][2] == "modus_ponens", expr)
        expr["lets"][-1][3][-1] = expr["lets"][0][0]
        altered = work / "altered.json"
        altered.write_text(json.dumps(forged))
        run(*checker, "check-archive", altered, reject="wrong premise")
        run("lean", "-R", work, source)
        controls(work, checker)
    print("Checked BI, downstream proofs, reborrowing, field restoration and rejected replay.")


if __name__ == "__main__":
    main()
