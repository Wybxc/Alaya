"""Typing under a binder using the same laws and different presentations."""
import json

from expressions import CHECK, ROOT, run
from lifting import without_sites
from witness import ELAB, HOST, direct, require

FLAGS = ("--profile", "stlc")
SOURCE = ROOT / "crates/examples/src/transport.rs"
INPUT = ROOT / "proofs/typing/transport.json"
REFERENCE = ROOT / "proofs/typing/program.json"
CASTS = {"Typing.cast_term", "Typing.cast_type"}
COMMON = {"Typing.image", "Typing.var_inv", "Tm.sub_var", "Typing.abs_inv", "Typing.lift",
          "Typing.abstract_term", "Tm.sub_abs", "Typing.app_inv", "Typing.apply_term",
          "Tm.sub_app", "Tm.induction", "proof.cut", "proof.obtain"}


def check_style(name, proof):
    extra = CASTS if name == "casts" else {"Eq.trans"} if name in ("rows", "hole") else set()
    require(set(proof["dependencies"]) == COMMON | extra, "unexpected substitution dependencies")
    require(proof["required"] == {"casts": 20, "rows": 22, "hole": 22}.get(name, 19),
            "lost part of the induction argument")


def controls(folder, profile):
    text = SOURCE.read_text()

    def change(name, old, new, reject=None):
        require(old in text, "stale transport edit")
        path = folder / (name + ".rs")
        path.write_text(text.replace(old, new, 1))
        data = run(ELAB, profile, path, reject=reject)
        if reject is None:
            program = path.with_suffix(".json")
            program.write_text(data)
            return program

    for name, before, after, why in [
        ("swapped", "shape, arrow", "arrow, shape", "next change in this direction"),
        ("missing", "shape, arrow", "shape", "missing equality proof"),
        ("reversed", "shape, arrow", "shape, Eq::symm(arrow)", "next change in this direction"),
        ("redex", "Eq::symm(redex)", "redex", "next change in this direction"),
        ("source", "a, body), arrow), lam)", "a, body), arrow), under)", "next change in this direction"),
        ("escape", "Eq::lift(shape), app", "Eq::lift(redex), app", "unknown local evidence redex"),
    ]:
        change(name, before, after, why)
    scoped = change("scoped", "transport(Eq::lift(shape), app)",
                    "#[using(app)] return transport(Eq::lift(shape), app);")
    run(CHECK, *FLAGS, "plan", scoped, reject="unavailable or ambiguous evidence shape")

    # Both exposed endpoints agree with the desired change. Only checking
    # the two internal premises catches this impossible composition.
    bad = change("bad_middle", "a, body), arrow), lam)",
                 "a, body), Eq::trans(arrow, arrow)), lam)")
    run(CHECK, *FLAGS, "plan", bad)
    direct(bad, "transitivity: endpoints differ", FLAGS, timeout=600)


def check(folder, profile):
    controls(folder, profile)
    def plan(name):
        [program] = without_sites((folder / (name + ".jobs.json")).read_text())
        return program

    short = plan("lift")
    require(short == plan("judgments"), "stating the rebuilt judgments changed the proof")
    rows, opened = plan("rows"), plan("hole")
    gaps = [(i, job) for i, job in enumerate(opened["jobs"]) if "assigned" not in job]
    require(len(gaps) == 1, "missing the local type equality hole")
    i, gap = gaps[0]
    original = rows["jobs"][i]
    require(gap["claim"]["name"] == original["claim"]["name"] + "/hole0" and
            "/Abs/" in gap["claim"]["name"] and original["role"] == "line1" and
            gap["claim"]["target"] == gap["claim"]["hypotheses"][gap["facts"].index("arrow")] and
            set(gap["claim"]["allowed"]) <= set(original["claim"]["allowed"]),
            "a different equality or extra rule was sent to the solver")
    opened["jobs"][i] = original
    require(opened == rows, "the local hole changed another judgment, proof or assembly")

    # Compare the exact first function of the two complete books.
    for name, fixed in [("casts", REFERENCE), ("judgments", INPUT)]:
        [proof] = json.loads((folder / (name + ".json")).read_text())["programs"]
        require(proof == json.loads(fixed.read_text())["programs"][0], "different substitution proof")
    require(run(HOST, profile, "transport") == INPUT.read_text() == run(ELAB, profile, SOURCE),
            "typing book differs between embedded program, Rust parser and installed input")
    base = json.loads(REFERENCE.read_text())
    updated = json.loads(INPUT.read_text())
    require(base["exports"] == updated["exports"] and
            [p[1] for p in base["programs"]] == [p[1] for p in updated["programs"]],
            "a declaration changed during the rewrite")
    for cast in sorted(CASTS):
        run(CHECK, *FLAGS, "--without", cast, "plan", REFERENCE, reject=f"rule {cast} is not allowed")
        run(CHECK, *FLAGS, "--without", cast, "plan", INPUT)
    run(CHECK, *FLAGS, "--without", "Eq.trans", "plan", folder / "rows.json",
        reject="missing composition rule for Eq")
    # Joint withdrawal of all three rules is also tested by TransportBook in Lean.
    first, second = direct(INPUT, flags=FLAGS, timeout=600)
    check_style("judgments", first)
    deps = set(second["dependencies"])
    require(second["required"] == 37 and not deps & (CASTS | {"Eq.trans"}) and
            {"lambda::substitution", "Step.application", "Typing.singleton"} <= deps,
            "preservation lost the beta argument or reintroduced a specialized cast")
    print("typing checked with application congruence and 56 explicit obligations")
