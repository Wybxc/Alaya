"""Meet explicit signatures at the existing independent program checker."""
import json

from expressions import CHECK, ROOT, run
from witness import ELAB, HOST, direct, require

FLAGS = ("--without", "Eq.trans")
OUT = ROOT / "out/functions"
SOLVE = ROOT / "target/debug/svr-solve"
SOURCE = ROOT / "crates/examples/src/functions.rs"
FROZEN = ROOT / "proofs/functions/program.json"
TEXT = SOURCE.read_text()


def write(name, text):
    path = OUT / name
    path.write_text(text)
    return path


def lower(name, text, reject=None):
    program = run(ELAB, OUT / "profile.json", write(name + ".rs", text), reject=reject)
    if not reject:
        return write(name + ".json", program)


def no_search(program, reject=None):
    return direct(program, reject, flags=FLAGS)


def check_variants():
    # The logic and policy remain fixed across these three variants.
    goal = "Eq::trans(ab, bc)"
    for i, expr in enumerate(["Eq::trans(auto(), bc)", "Eq::trans(ab, _)", "auto()"]):
        program = lower(f"hole{i}", TEXT.replace(goal, expr))
        no_search(program, "unfilled hole")
        requests = write(f"requests{i}.json", run(CHECK, *FLAGS, "plan", program))
        receipt = write(f"receipt{i}.json", run(SOLVE, requests))
        require(json.loads(run(CHECK, *FLAGS, "check", program, receipt))["ok"],
                "the explicitly requested hole did not replay")
    no_search(lower("wrong", TEXT.replace(goal, "Eq::trans(bc, bc)")), "transitivity")
    no_search(lower("hidden", TEXT.replace("pub fn trans", "#[using(ab)] pub fn trans")),
              "unavailable or ambiguous evidence bc")
    lower("mixed", TEXT.replace("pub fn trans", "#[ensures(True)] pub fn trans"),
          "cannot mix")
    lower("empty", TEXT.replace(goal, ""), "missing proof result")
    lower("double", TEXT.replace("ab: Proof", "a: Proof"), "already denotes a value")
    lower("wrong-role", TEXT.replace("step(a, ha)", "step(ha, ha)"), "unknown value ha")
    lower("missing", TEXT.replace(goal, "if a == b { " + goal + " }"), "both branches")


def check_bindings(plans, report):
    mapping = plans[3]["jobs"]
    require([j["role"] for j in mapping] == ["package", "assert", "return"]
            and [j["facts"] for j in mapping] == [["step", "found"],
                 ["ha", "step", "found"], ["hs", "ha", "step", "found"]],
            "a proof or witness crossed a binding")
    require(report[3]["dependencies"] == ["proof.cut", "proof.obtain"]
            and report[4]["required"] == 6, "unexpected package assembly")
    # Binding an unopened package to one variable keeps the proof intact.
    pair = "let (a, ha) = found;"
    named = "let package = found; let (a, ha) = package;"
    no_search(lower("named", TEXT.replace(pair, named)))
    # The exact same elimination consumes a fully applied public function.
    call = "#[using(unpack, found)] let (a, ha) = unpack(r, found);"
    no_search(lower("called", TEXT.replace(pair, call)))
    lower("package_as_value", TEXT.replace(pair, "let a = found;"), "unknown value a")
    lower("witness_as_fact", TEXT.replace("step(a, ha);", "step(a, a);"),
          "unknown local evidence a")
    lower("same_name", TEXT.replace(pair, "let (a, a) = found;"), "already denotes a value")
    lower("unit_pair", TEXT.replace(pair, "let (a, ha) = step;"), "expected an existential")
    lower("no_witness", TEXT.replace("let (a, ha) = greater(n);", "let a = greater(n);"),
          "unknown value a")
    no_search(lower("missing_premise", TEXT.replace("step(a, ha);", "step(a);")),
              "target mismatch")
    no_search(lower("unused_wrong", TEXT.replace(pair, pair + " let bad: Proof<False> = ha;")),
              "target mismatch")
    no_search(lower("wrong_witness", TEXT.replace("(b, bound)", "(a, bound)")), "target mismatch")
    no_search(lower("foreign", TEXT.replace(pair, "#[using(step)] " + pair)),
              "unavailable or ambiguous evidence found")


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    profile = write("profile.json", run(CHECK, *FLAGS, "catalog"))
    require("Eq.trans" not in {r["id"] for r in json.loads(profile.read_text())["catalog"]["rules"]},
            "transitivity lemma still registered")
    program = lower("functions", TEXT)
    require(program.read_bytes() == FROZEN.read_bytes()
            and run(HOST, profile, "functions") == FROZEN.read_text(), "changed staged program")
    run(CHECK, "plan", program, reject="direct goal alias Eq.trans")
    report = no_search(program)
    plans = json.loads(run(CHECK, *FLAGS, "plan", program))["plans"]
    require(len(plans) == len(report) == 5, "lost a proof function")
    require(all(not r["dependencies"] for r in report[:3]), "unexpected rule dependency")
    require(plans[0]["jobs"][0]["assigned"]["steps"] ==
            [[0, ["hyp", 1]], [0, ["hyp", 0]], [0, ["trans", 0, 1]]], "changed explicit transitivity")
    job = plans[1]["jobs"][0]
    require(job["role"] == "exists" and job["claim"]["hypotheses"] == [job["claim"]["target"]]
            and job["assigned"]["steps"] == [[0, ["hyp", 0]]], "unpack chose a witness")
    print("explicit functions replayed without search or access to Eq.trans")
    check_variants()
    check_bindings(plans, report)


if __name__ == "__main__":
    main()
