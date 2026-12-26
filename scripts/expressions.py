"""Check the named proof syntax against saved obligations in fresh processes."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "out/expressions"
CHECK = ROOT / ".lake/build/bin/svr-proof"
QUOTE = ROOT / "target/debug/svr-quote"
LINK = ROOT / ".lake/build/bin/svr-link"


def write(name, data):
    path = OUT / name
    path.write_text(data if isinstance(data, str) else json.dumps(data))
    return path


def run(*args, reject=None, timeout=240):
    result = subprocess.run(args, text=True, cwd=ROOT, capture_output=True, timeout=timeout)
    if reject is None:
        if result.returncode != 0:
            raise RuntimeError((args, result.returncode, result.stdout[:500], result.stderr[:500]))
        return result.stdout
    if result.returncode != 1 or reject not in result.stdout + result.stderr:
        raise AssertionError((args, reject, result.returncode, result.stdout[:500], result.stderr[:500]))
    print("rejected", args[0].name, reject)


def rust_module(folder, jobs, rust):
    # Check both the real staging macro and the human-facing parser.
    run("rustc", "--edition=2024", "--crate-name", folder, "--crate-type=lib", "--emit=metadata",
        "--extern", "svr_proof=target/debug/libsvr_proof.rlib",
        "-L", "dependency=target/debug/deps", rust, "-o", OUT / (folder + ".rmeta"))
    return json.loads(run(QUOTE, "parse", jobs, rust))


def check_roundtrip(folder, profile, program, evidence, api=None):
    quoted = json.loads(run(CHECK, "quote", evidence))
    if api:
        planner = [LINK, "library", api, program]
        checker = [LINK, "exports", api, program]
    else:
        planner = [CHECK, *profile, "plan", program]
        checker = [CHECK, *profile, "check-source", program]
    jobs = write(folder + ".jobs.json", run(*planner))
    src = run(QUOTE, "print", jobs, write(folder + ".named.json", quoted))
    rust = write(folder + ".rs", src)
    recovered = rust_module(folder, jobs, rust)
    canonical = write(folder + "_canonical.rs", run(CHECK, "source", evidence))
    lean = json.loads(run(CHECK, "read-source", canonical))
    independent = rust_module(folder + "_canonical", jobs, canonical)
    if not (recovered == quoted == lean == independent):
        raise AssertionError(f"{folder}: different evidence across Rust and Lean readers")
    named = write(folder + ".read.json", recovered)
    closed = json.loads(run(CHECK, "elaborate", named))
    if closed != json.loads(evidence.read_text()):
        raise AssertionError(f"{folder}: quotation changed the derivation")
    path = write(folder + ".replayed.json", closed)
    # Read, elaborate and recheck from the canonical source. The
    # public-link checker also checks its full library API.
    checked = json.loads(run(*checker, path if api else canonical))
    if not checked["ok"]:
        raise AssertionError("missing replay result")
    print(folder, len(quoted["expressions"]), "quoted obligations replayed")
    return quoted


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    for folder, profile in [("lambda", ["--profile", "stlc"]), ("trees", ["--profile", "trees"]),
                            ("fundamentals", [])]:
        root = ROOT / "proofs" / folder
        q = check_roundtrip(folder, profile, root / "program.json", root / "evidence.json")
    root = ROOT / "fixtures/m2"
    check_roundtrip("simplification", [], root / "law.program.json", root / "law.evidence.json")
    check_roundtrip("explicit", ["--profile", "simplify"], root / "explicit.program.json",
                    root / "explicit.evidence.json")

    root = ROOT / "proofs/smart_add"
    check_roundtrip("smart_add", ["--profile", "zero"], root / "program.json", root / "evidence.json")

    root = ROOT / "proofs/limits/public"
    check_roundtrip("limits", [], root / "program.json", root / "evidence.json", root / "api.json")

    canonical = (OUT / "simplification_canonical.rs").read_text()
    for mutation in [canonical[:-6], canonical + "ignored ", canonical.replace("let p0", "let q0", 1)]:
        if mutation == canonical:
            raise AssertionError("source mutation missed")
        run(CHECK, "read-source", write("broken.rs", mutation), reject="expected canonical")
    renamed = canonical.replace("let p0 =", "let p00 =", 1)
    run(CHECK, "read-source", write("alternate_name.rs", renamed), reject="noncanonical")
    altered = canonical.replace('rule( "Expr.simplify_const"', 'rule( "Expr.simplify_var"', 1)
    if altered == canonical:
        raise AssertionError("expected the constant rule")
    run(CHECK, "check-source", ROOT / "fixtures/m2/law.program.json", write("wrong_rule.rs", altered),
        reject="simplification::eval_simplify/Const/post / step")
    for kind, error in [("hole", "unfilled hole"), ("duplicate", "duplicate name"),
                        ("reference", "unknown name"), ("arity", "wrong number")]:
        mutated = deepcopy(q)
        e = mutated["expressions"][0][1]
        if kind == "hole":
            e["lets"][0][2] = {"hole": None}
        elif kind == "duplicate":
            e["lets"].append(e["lets"][0])
        elif kind == "reference":
            e["result"] = "absent"
        else:
            e["lets"][0][2:] = ["trans", []]
        run(CHECK, "elaborate", write("invalid.json", mutated), reject=error)


def coverage():
    from collections import Counter
    expected = set("hyp fact weaken intro specialize apply pair first second witness casesExists "
                   "refl symm trans congr funext rewrite transport convert beta unfold".split())
    steps, scopes = Counter(), Counter()
    count = 0
    for folder in ["lambda", "trees", "fundamentals", "simplification", "explicit", "smart_add", "limits", "authored"]:
        for _, proof in json.loads((OUT / f"{folder}.replayed.json").read_text())["answers"]:
            steps.update(op[0] for _, op in proof["steps"])
            scopes.update(kind for _, kind, _ in proof["scopes"])
            count += 1
    if steps.keys() != expected or scopes.keys() != {"assume", "var"}:
        raise AssertionError((steps, scopes))
    print(f"Roundtrips covered {count} proofs, {sum(steps.values())} steps, "
          f"{len(steps)} inferences, {len(scopes)} binders")


if __name__ == "__main__":
    main()
