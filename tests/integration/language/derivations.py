"""Exercise the canonical source theorem on independently specified derivations."""
import json
from pathlib import Path
import tempfile

from tests.support.replay import CHECK, ELAB, ROOT, KernelBatch, require, run, compile_rust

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
    return dict(format="alaya/specification/1", law=declaration, allowed=list(allowed))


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

    # No A-valued constant. Mapping an existential needs a genuinely
    # arbitrary local witness and a quantified premise in scope.
    pred = ["arr", A, PROP]
    r = app(var(2), var(0))
    s = app(var(1), var(0))
    found = bind("Exists", A, r)
    step = bind("Forall", A, app(symbol("Imp"), r, s))
    into = bind("Exists", A, s)
    under = bind("Exists", A, app(var(2), var(0)))
    yield law("map", [["r", pred], ["s", pred]], s, params=1,
              pre=[["found", found], ["step", step]], result=A), derivation(
        [[0, "var", pred], [1, "var", pred], [2, "assume", found], [3, "assume", step],
         [4, "var", A], [5, "assume", r]],
        [[4, ["hyp", 1]], [6, ["hyp", 1]], [6, ["specialize", 1, [var(0)]]],
         [6, ["hyp", 0]], [6, ["apply", 2, 3]], [6, ["witness", under, var(0), 4]],
         [5, ["intro", 5]], [4, ["intro", 6]], [4, ["casesExists", 0, 7, into]]] +
        [[i, ["intro", 11-i]] for i in reversed(range(4))])

    # These source names would be proof-frame or free-value indices
    # without the independent header namespace. Test ordered permissions
    # with two available but unneeded rules.
    pair = app(symbol("Eq", A), var(1), var(0))
    yield law("indices", [["x0", A], ["s3", A]], pair, params=1, pre=[["p0", pair]],
              allowed=["Int.lt_add_one", "Nat.le_step"]), derivation(
        [[0, "var", A], [1, "var", A], [2, "assume", pair]],
        [[3, ["hyp", 0]], [2, ["intro", 0]], [1, ["intro", 1]], [0, ["intro", 2]]])


def main():
    with tempfile.TemporaryDirectory(prefix="derivations-", dir=ROOT / "target") as out:
        check(Path(out))


def check(folder):
    def write(file, value):
        path = folder / file
        path.write_text(value if isinstance(value, str) else json.dumps(value))
        return path

    profile = write("profile.json", run(CHECK, "catalog"))
    generated = {}
    batch = KernelBatch()
    round_trips = []
    for spec, cert in cases():
        name = spec["law"]["id"].split("::")[1]
        header = write(name + ".spec.json", spec)
        d = write(name + ".certificate.json", cert)
        original = batch.add("check-derivation", header, d)
        file = write(name + ".rs", run(CHECK, "write-function", header, d))
        ir = write(name + ".program.json", run(ELAB, profile, file))
        # No external program can solve holes. Only the specification, source
        # and proposed lowering are inputs to the independent reader.
        reviewed = batch.add("check-function", header, file, ir)
        round_trips.append((name, spec, cert, original, reviewed))
        generated[name] = (header, d, file, ir)
    compile_rust(folder, [files[2] for files in generated.values()])

    header, _, source, ir = generated["unpack"]
    text = source.read_text()
    text_only = (header, source)
    for key, old, new in [("post", "( r )( result )", 'symbol!( "True" )'),
                          ("rules", '#[using( )]', '#[using( "Int.lt_add_one" , )]')]:
        require(text.count(old) == 1, f"no unique mutation site for {old}")
        batch.add("check-function", header, write(f"changed-{key}.rs", text.replace(old, new)),
                  reject="different declaration or permissions")

    for field in ["contract", "permission", "proof", "exports"]:
        book = json.loads(ir.read_text())
        _, declaration, code = book["programs"][0]
        if field == "contract":
            declaration["ensures"] = symbol("True")
        if field == "permission":
            code["contract"][1][1] = ["Int.lt_add_one"]
        if field == "proof":
            code["contract"][1][2][0]["result"] = "p0"
        if field == "exports":
            book["exports"] = []
        batch.add("check-function", header, source, write(f"changed-{field}.json", book),
                  reject="wrong module or exports" if field == "exports" else "Rust lowering differs")

    header, d, source, ir = generated["next"]
    spec = json.loads(header.read_text())
    spec["allowed"] = []
    denied = write("denied.spec.json", spec)
    batch.add("check-derivation", denied, d, reject="not allowed")
    same = write("denied.rs", run(CHECK, "write-function", denied, d))
    batch.add("check-function", denied, same, reject="not allowed")
    batch.add("check-function", denied, source, ir, reject="different declaration or permissions")

    header, d, source, ir = generated["map"]
    spec = json.loads(header.read_text())
    spec["law"]["requires"][0][0] = "r"
    run(CHECK, "write-function", write("collision.spec.json", spec), d,
        reject="unrepresentable proof function")
    # A local witness may not be referenced one scope earlier.
    text = source.read_text()
    escape = text.replace("within( s5 , specialize( p1 , s4 )", "within( s3 , specialize( p1 , s4 )")
    require(escape != text, "no witness scope to mutate")
    batch.add("check-function", header, write("escape.rs", escape),
              reject="expected a canonical proof function")

    header, _, source, ir = generated["indices"]
    spec = json.loads(header.read_text())
    spec["allowed"].reverse()
    batch.add("check-function", write("reordered.spec.json", spec), source, ir,
              reject="different declaration or permissions")

    # A failure must not poison the next environment. Recheck a valid
    # function without supplying a Rust lowering after all mutations.
    direct = batch.add("check-function", *text_only)
    results = batch.check(folder)
    require(not results[direct]["lowering_checked"], "text replay required a proposed lowering")
    for name, spec, cert, first, second in round_trips:
        original, reviewed = results[first], results[second]
        require(original["ok"] and reviewed["ok"] and reviewed["direct"]
                and reviewed["claim"] == original["claim"] and reviewed["lowering_checked"],
                f"{name}: changed judgment")
        require(reviewed["evidence"]["answers"] == [[spec["law"]["id"], cert]],
                f"{name}: changed scope, step or reference")
    print("Reconstructed", ", ".join(generated), "from standalone derivations", flush=True)


if __name__ == "__main__":
    main()
