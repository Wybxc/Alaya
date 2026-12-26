"""Start with standalone Alaya derivations. No prior program or answer list."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

from expressions import CHECK, ROOT, run
from witness import ELAB, require

OUT = ROOT / "out/programs"
A = ["param", 0]
PROP = ["prop"]
INT = ["con", "Int", []]


def var(i):
    return ["var", i]


def app(f, *xs):
    for x in xs:
        f = ["app", f, x]
    return f


def symbol(f, *types):
    return ["const", f, list(types)]


def bind(name, ty, body):
    return app(symbol(name, ty), ["lam", ty, body])


def law(name, args, post, *, params=0, pre=(), result=None, allowed=()):
    declaration = dict(id="synth::" + name, params=params, args=args, requires=list(pre),
                       result=result, ensures=post, decreases=None)
    return dict(format="svr/specification/1", law=declaration, allowed=list(allowed))


def derivation(scopes, steps):
    return dict(format="alaya/certificate/1", scopes=scopes, steps=steps, conclusion=len(steps)-1)


def cases():
    proposition = bind("Forall", PROP, app(symbol("Imp"), var(0), var(0)))
    implication = [[2, ["hyp", 0]], [1, ["intro", 0]], [0, ["intro", 1]]]
    yield law("identity", [], proposition), derivation(
        [[0, "var", PROP], [1, "assume", var(0)]], implication)

    # Two type parameters, a higher-order argument, two named premises.
    b = ["param", 1]
    relation = ["arr", A, ["arr", b, PROP]]
    pair = app(var(2), var(1), var(0))
    eq = app(symbol("Eq", b), var(0), var(0))
    theorem = law("telescope", [["rel", relation], ["x", A], ["y", b]],
                  app(symbol("And"), eq, pair), params=2, pre=[["xy", pair], ["yy", eq]])
    yield theorem, derivation(
        [[0, "var", relation], [1, "var", A], [2, "var", b],
         [3, "assume", pair], [4, "assume", eq]],
        [[5, ["hyp", 0]], [5, ["hyp", 1]], [5, ["pair", 0, 1]]] +
        [[i, ["intro", 6-i]] for i in reversed(range(5))])

    r = ["arr", A, PROP]
    post = app(var(1), var(0))
    exists = bind("Exists", A, post)
    yield law("unpack", [["r", r]], post, params=1, pre=[["h", exists]], result=A), derivation(
        [[0, "var", r], [1, "assume", exists]], implication)

    # A concrete witness whose proof needs an actual registered theorem.
    greater = app(symbol("Int.lt"), var(1), var(0))
    one = app(symbol("Int.ofNat"), app(symbol("Nat.succ"), symbol("Nat.zero")))
    next_value = app(symbol("Int.add"), var(0), one)
    yield law("next", [["n", INT]], greater, result=INT, allowed=["Int.lt_add_one"]), derivation(
        [[0, "var", INT]],
        [[1, ["fact", "Int.lt_add_one", []]], [1, ["specialize", 0, [var(0)]]],
         [1, ["witness", bind("Exists", INT, greater), next_value, 1]], [0, ["intro", 2]]])


def write(name, value):
    path = OUT / name
    path.write_text(value if isinstance(value, str) else json.dumps(value))
    return path


def replay(spec, source, lowered=None):
    with tempfile.TemporaryDirectory() as folder:
        args = [CHECK, "check-theorem"]
        for file in [spec, source] + ([lowered] if lowered else []):
            # The original certificate, previous programs and answer files
            # are not available as inputs in this verifier's directory.
            Path(folder, file.name).write_bytes(file.read_bytes())
            args.append(file.name)
        result = subprocess.run(args, cwd=folder, capture_output=True, timeout=180,
                                text=True, env=dict(os.environ, PATH=folder))
        require(result.returncode == 0, (spec.name, result.stdout[:380], result.stderr[:380]))
        return json.loads(result.stdout)


def roundtrip(profile, spec, cert):
    name = spec["law"]["id"].split("::")[1]
    header = write(name + ".spec.json", spec)
    d = write(name + ".certificate.json", cert)
    original = json.loads(run(CHECK, "check-derivation", header, d))
    require(original["ok"], "Alaya rejected the original proof")
    file = write(name + ".rs", run(CHECK, "write-theorem", header, d))
    run("rustc", "--edition=2024", "--crate-name", "proof_" + name, "--crate-type=lib",
        "--emit=metadata", "--extern", "svr_proof=target/debug/libsvr_proof.rlib",
        "-L", "dependency=target/debug/deps", file, "-o", OUT / (name + ".rmeta"))
    ir = write(name + ".program.json", run(ELAB, profile, file))
    actual = json.loads(ir.read_text())["programs"][0]
    require(actual[1] == spec["law"], "the Rust lowering changed the law")
    require(actual[2]["contract"][1][1] == spec["allowed"], "different allowlist")
    for proposed in [None, ir]:
        checked = replay(header, file, proposed)
        require(checked["ok"] and checked["direct"] and checked["claim"] == original["claim"]
                and checked["lowering_checked"] == bool(proposed), "judgment was not preserved")
        require(checked["evidence"]["answers"] == [[spec["law"]["id"], cert]],
                "different elaborated proof")
    print(name, len(cert["steps"]), "steps checked directly, from text, and via the Rust lowering")
    return header, d, file, ir


def negative(unpack, registered):
    header, d, source, ir = unpack
    text = source.read_text()
    for label, old, new in [
            ("post", "( r )( result )", "True"),
            ("pre", "#[requires(h,", "#[requires(extra,"),
            ("result", " -> T0 {", " -> Prop {"),
            ("name", "fn unpack", "fn chosen"),
            ("permission", "#[using()]", '#[using("Int.lt_add_one")]')]:
        require(text.count(old) == 1, (label, old))
        run(CHECK, "check-theorem", header, write(label + ".rs", text.replace(old, new)),
            reject="expected the fixed header")
    run(CHECK, "check-theorem", header, write("indices.rs", text.replace("let p0", "let p00")),
        reject="noncanonical theorem spelling")
    run(CHECK, "check-theorem", header, write("premise.rs", text.replace("premise( 0", "premise( 2")),
        reject="no assumption 2")
    for field in ["location", "contract", "permission", "proof", "exports"]:
        book = json.loads(ir.read_text())
        site, declaration, code = book["programs"][0]
        if field == "location":
            site[1] += 1
        if field == "contract":
            declaration["ensures"] = symbol("True")
        if field == "permission":
            code["contract"][1][1] = ["Int.lt_add_one"]
        if field == "proof":
            code["contract"][1][2][0]["result"] = "p0"
        if field == "exports":
            book["exports"] = []
        run(CHECK, "check-theorem", header, source, write("changed-" + field + ".json", book),
            reject="wrong module or exports" if field == "exports" else "Rust lowering differs")

    header, d, source, ir = registered
    spec = json.loads(header.read_text())
    spec["allowed"] = []
    denied = write("denied.spec.json", spec)
    run(CHECK, "check-derivation", denied, d, reject="not allowed")
    same_proof = write("denied.rs", run(CHECK, "write-theorem", denied, d))
    run(CHECK, "check-theorem", denied, same_proof, reject="not allowed")
    run(CHECK, "check-theorem", denied, source, ir, reject="expected the fixed header")


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    profile = write("profile.json", run(CHECK, "catalog"))
    examples = [roundtrip(profile, spec, cert) for spec, cert in cases()]
    negative(examples[2], examples[3])


if __name__ == "__main__":
    main()
