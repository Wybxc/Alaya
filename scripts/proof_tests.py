"""Each rejection must come from the intended layer and carry its specific diagnostic."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "out/proof-tests"
CHECK = ROOT / ".lake/build/bin/svr-proof"
ELAB = ROOT / "target/debug/svr-elab"
SOLVE = ROOT / "target/debug/svr-solve"
PROFILE = OUT / "catalog.json"
CORE = (ROOT / "crates/examples/src/core.rs").read_text()
SAMPLE = (ROOT / "crates/examples/src/reasoning.rs").read_text()
RESULTS = []


def command(*args, reject=None):
    r = subprocess.run(args, text=True, cwd=ROOT, capture_output=True, timeout=180)
    if reject is None:
        if r.returncode != 0:
            raise RuntimeError((args, r.returncode, r.stdout[:500], r.stderr[:500]))
        return json.loads(r.stdout)
    if args[0] == CHECK:
        data = json.loads(r.stdout)
        if data.get("ok") is not False:
            raise AssertionError((args, "did not reject"))
        diagnostic = data["diagnostic"]
    else:
        if not r.stderr.startswith("Error: "):
            raise AssertionError((args, r.stderr[:500]))
        diagnostic = r.stderr
    if r.returncode != 1 or reject not in diagnostic:
        raise AssertionError((args, r.returncode, reject, diagnostic[:500]))
    label = f"{args[0].name} {reject}"
    print("rejected", label)
    RESULTS.append(label)


def write(name, value):
    path = OUT / name
    path.write_text(json.dumps(value) if not isinstance(value, str) else value)
    return path


def elab(text, reject=None):
    return command(ELAB, PROFILE, write("source.rs", text), reject=reject)


def plan(program, reject=None):
    return command(CHECK, "plan", write("program.json", program), reject=reject)


def solve(jobs, reject=None):
    return command(SOLVE, write("jobs.json", jobs), reject=reject)


def check(program, cert, reject=None):
    return command(CHECK, "check", write("program.json", program),
                   write("evidence.json", cert), reject=reject)


def change(source, before, after):
    if source.count(before) != 1:
        raise ValueError(f"ambiguous mutation {before}")
    return source.replace(before, after)


def one(program, evidence, name):
    d = deepcopy(program)
    target = d["module"] + "::" + name
    d["programs"] = [p for p in d["programs"] if p[1]["id"] == target]
    d["exports"] = [target]
    assert len(d["programs"]) == 1
    return d, {**evidence, "answers": [a for a in deepcopy(evidence["answers"])
                                      if a[0].startswith(target + "/")]}


def main():
    OUT.mkdir(exist_ok=True, parents=True)
    write("catalog.json", command(CHECK, "catalog"))
    program = elab(SAMPLE)
    jobs = plan(program)
    receipt = solve(jobs)
    report = check(program, {**receipt, "answers": receipt["answers"][::-1]})
    if report["ok"] is not True or len(report["theorems"]) != len(program["programs"]):
        raise AssertionError("incomplete positive replay")
    by_name = {r["theorem"].split("::")[-1]: r for r in report["theorems"]}
    for name, dep in [("select", "proof.if"), ("bounds", "Int.le_trans"),
                      ("equalities", "Eq.trans"), ("named", "Int.le_of_lt")]:
        if dep not in by_name[name]["dependencies"]:
            raise AssertionError((name, dep))
    # An allowed rule need not be used. The irrelevant assertion is still mandatory.
    if "Int.lt_add_one" in by_name["keep_assertion"]["dependencies"]:
        raise AssertionError("unexpected dependency")
    fixed, valid = one(program, receipt, "keep_assertion")
    gone = deepcopy(valid)
    del gone["answers"][0]
    check(fixed, gone, "coverage: missing reasoning::keep_assertion/assert")
    duplicate = deepcopy(valid)
    duplicate["answers"].append(duplicate["answers"][0])
    check(fixed, duplicate, "coverage: duplicate answer")
    extra = deepcopy(valid)
    extra["answers"][0][0] += "/extra"
    check(fixed, extra, "coverage: unexpected")
    hidden = deepcopy(valid)
    hidden["answers"][0][1]["steps"][0][1][1] = 1
    check(fixed, hidden, "scope: no assumption 1")
    bad = deepcopy(valid)
    bad["answers"][0][1]["steps"].append([0, ["fact", "Int.le_refl", []]])
    check(fixed, bad, "permission: rule Int.le_refl is not allowed")
    altered = deepcopy(fixed)
    altered["programs"][0][2]["establish"][2][1][1][1] = "Int.lt"
    check(altered, valid, "conclusion: target mismatch")
    # The producer could solve a different, easier program. Its file cannot replace the plan.
    easier = deepcopy(fixed)
    easier["programs"][0][2] = easier["programs"][0][2]["establish"][-1]
    check(fixed, solve(plan(easier)), "coverage:")
    # Keep the same case labels, change the returned value in only one arm.
    wrong = elab(change(SAMPLE, "return bound;", "return x;"))
    wrong, old_answers = one(wrong, receipt, "select")
    check(wrong, old_answers, "target mismatch")
    elab(change(CORE, "append_assoc(tail, ys, zs)", "List::append_assoc(tail, ys, zs)"),
         "expected a proof call")
    plan(elab(change(CORE, "eval_subst(x, s, env);", "eval_subst(e, s, env);")), "decreases:")
    plan(elab(change(CORE, "Const(_) | Var(_)", "Const(_)")), "coverage: expected all cases")
    plan(elab(change(CORE, "return b;", "return;")), "witness: missing return")
    plan(elab(change(SAMPLE, "b <= c;", "a <= c;")), "calc: gap")
    elab(change(CORE, "Const(_) | Var(_) => {}", "Const(_) | Var(_) => { eval_subst(x, s, env); }"),
         "scope: unknown value x")
    elab(change(CORE, "e: Expr, s:", "e: u64, s:"), "unknown type u64")
    elab(change(CORE, "return b;", "return start;"), "scope: unknown value start")
    forged = deepcopy(fixed)
    forged["programs"][0][2]["establish"][2] = ["var", 50]
    plan(forged, "scope: unbound lexical slot")
    alias = """#[svr_proof::module] pub mod bad {
      #[theorem] #[ensures(n <= n)] fn renamed(n: Int) { Int::le_refl(n); }
    }"""
    plan(elab(alias), "link: direct goal alias Int.le_refl")
    cycle = """#[svr_proof::module] pub mod bad {
      #[theorem] #[ensures(p)] fn f(p: Prop) { g(p); }
      #[theorem] #[ensures(p)] fn g(p: Prop) { f(p); }
    }"""
    elab(cycle, "expected a proof call")
    pick = change(CORE, "let b = greater(a);",
                  "#[by(assumption)] assert!(a == n + 1); let b = greater(a);")
    solve(plan(elab(pick)), "no local assumption matches")
    failed = change(SAMPLE, "assert!(x <= y);", "assert!(x < y);")
    solve(plan(elab(failed)), "no local assumption matches")
    # Search diagnostics are supplementary. Demand an independent rejection
    # of the shortcut with an actual attempted derivation for each leaf.
    invalid, _ = one(elab(pick), {"answers": []}, "two_steps")
    proposed = solve(plan(one(elab(CORE), {"answers": []}, "two_steps")[0]))
    steps = dict(proposed["answers"])
    first = deepcopy(valid["answers"][0][1])
    forged_answers = []
    for job in plan(invalid)["plans"][0]["jobs"]:
        key = job["claim"]["name"]
        forged_answers.append([key, steps.get(key, first)])
    check(invalid, {**valid, "answers": forged_answers}, "assert / conclusion: target mismatch")
    bad_ir = deepcopy(fixed)
    bad_ir["programs"][0][2] = {"invoke": [[1, 1], "", ["reasoning::future", [], []],
                                            ["auto", None], bad_ir["programs"][0][2]]}
    plan(bad_ir, "rule: unknown or ambiguous reasoning::future")
    write("checks.json", {"accepted": report, "rejected": RESULTS})
    print(f"{len(receipt['answers'])} mandatory leaves checked, {len(RESULTS)} rejection probes passed")


if __name__ == "__main__":
    main()
