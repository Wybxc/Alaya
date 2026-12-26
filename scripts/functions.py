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
        if i == 0:
            hole = json.loads(requests.read_text())["plans"][0]["jobs"][0]["claim"]
            require("Int.lt_add_one" not in hole["allowed"], "hole inherited the full catalog")
            bad = json.loads(receipt.read_text())
            bad["answers"][0][1]["steps"].append([0, ["fact", "Int.lt_add_one", []]])
            run(CHECK, *FLAGS, "check", program, write("extra-rule.json", json.dumps(bad)),
                reject="permission: rule Int.lt_add_one is not allowed")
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
    call = "let (a, ha) = unpack(r, found);"
    no_search(lower("called", TEXT.replace(pair, call)))
    lower("package_as_value", TEXT.replace(pair, "let a = found;"), "unknown value a")
    lower("witness_as_fact", TEXT.replace("step(a, ha);", "step(a, a);"),
          "unknown local evidence a")
    lower("same_name", TEXT.replace(pair, "let (a, a) = found;"), "already denotes a value")
    lower("unit_pair", TEXT.replace(pair, "let (a, ha) = step;"), "expected an existential")
    lower("no_witness", TEXT.replace("let (a, ha) = greater(n);", "let a = greater(n);"),
          "unknown value a")
    lower("missing_premise", TEXT.replace("step(a, ha);", "step(a);"),
          "missing proof argument")
    no_search(lower("unused_wrong", TEXT.replace(pair, pair + " let bad: Proof<False> = ha;")),
              "target mismatch")
    no_search(lower("wrong_witness", TEXT.replace("(b, bound)", "(a, bound)")), "target mismatch")
    no_search(lower("foreign", TEXT.replace(pair, "#[using(step)] " + pair)),
              "unavailable or ambiguous evidence found")


def check_access(plans):
    # The linked ceiling is identical even at sites mentioning no rule.
    names = [r["id"] for r in json.loads((OUT / "profile.json").read_text())["catalog"]["rules"]]
    earlier = []
    for plan in plans:
        for job in plan["jobs"]:
            require(job["claim"]["allowed"] == names + earlier, "proof picked its own palette")
        earlier.append(plan["claim"]["name"])
    first = "let first = Int::next_le_of_lt(ha);"
    full = TEXT.replace("Int::next_le_of_lt(ha)", "Int::next_le_of_lt(n, a, ha)").replace(
        "Int::lt_of_le_of_lt(first, hb)", "Int::lt_of_le_of_lt(n + 1, a, b, first, hb)")
    require(lower("full_args", full).read_bytes() == FROZEN.read_bytes(),
            "recovery changed two_steps")
    narrow = TEXT.replace(first, "#[using(ha, Int::next_le_of_lt)] " + first)
    narrowed = lower("narrow", narrow)
    no_search(narrowed)
    jobs = json.loads(run(CHECK, *FLAGS, "plan", narrowed))["plans"][4]["jobs"]
    require(jobs[3]["claim"]["allowed"] == ["Int.next_le_of_lt"]
            and jobs[3]["facts"] == ["ha"], "narrowing lost")
    no_search(lower("no_rule", TEXT.replace(first, "#[using(ha)] " + first)),
              "permission: rule Int.next_le_of_lt is not allowed")
    no_search(lower("no_fact", TEXT.replace(first, "#[using(Int::next_le_of_lt)] " + first)),
              "unavailable or ambiguous evidence ha")
    # Generate with the full host profile, then remove a rule independently
    # at the verifier. A reference in the source cannot restore that rule.
    solo = "#[svr_proof::module] pub mod functions { " + TEXT[TEXT.index("pub fn two_steps"):]
    direct(lower("removed", solo), "permission: rule Int.next_le_of_lt is not allowed",
           flags=("--without", "Int.next_le_of_lt"))
    restricted = TEXT.replace("pub fn trans", "#[using(ab)] pub fn trans")
    hole = lower("narrow_hole", restricted.replace("Eq::trans(ab, bc)", "Eq::trans(hole(a == b), hole(b == c))"))
    requests = json.loads(run(CHECK, *FLAGS, "plan", hole))["plans"][0]["jobs"]
    require(len(requests) == 2 and all(not j["claim"]["allowed"] and j["facts"] == ["ab"]
                                       for j in requests), "holes escaped an explicit restriction")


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
    check_access(plans)


if __name__ == "__main__":
    main()
