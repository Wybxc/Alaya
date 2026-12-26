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


def run(*args, reject=None):
    result = subprocess.run(args, text=True, cwd=ROOT, capture_output=True, timeout=240)
    if reject is None:
        if result.returncode != 0:
            raise RuntimeError((args, result.returncode, result.stdout[:500], result.stderr[:500]))
        return result.stdout
    if result.returncode != 1 or reject not in result.stdout + result.stderr:
        raise AssertionError((args, reject, result.returncode, result.stdout[:500], result.stderr[:500]))
    print("rejected", args[0].name, reject)


def check_roundtrip(folder, profile, program, evidence, api=None):
    quoted = json.loads(run(CHECK, "quote", evidence))
    if api:
        planner = [LINK, "library", api, program]
        checker = [LINK, "exports", api, program]
    else:
        planner = [CHECK, *profile, "plan", program]
        checker = [CHECK, *profile, "check-expressions", program]
    jobs = write(folder + ".jobs.json", run(*planner))
    src = run(QUOTE, "print", jobs, write(folder + ".named.json", quoted))
    rust = write(folder + ".rs", src)
    # Cargo's staging macro retains this very file for the host driver.
    run("rustc", "--edition=2024", "--crate-type=lib", "--emit=metadata",
        "--extern", "svr_proof=target/debug/libsvr_proof.rlib",
        "-L", "dependency=target/debug/deps", rust, "-o", OUT / (folder + ".rmeta"))
    recovered = json.loads(run(QUOTE, "parse", jobs, rust))
    if recovered != quoted:
        raise AssertionError(f"{folder}: Rust source changed the proof")
    named = write(folder + ".read.json", recovered)
    closed = json.loads(run(CHECK, "elaborate", named))
    if closed != json.loads(evidence.read_text()):
        raise AssertionError(f"{folder}: quotation changed the derivation")
    path = write(folder + ".replayed.json", closed)
    # Re-elaborate the re-parsed expressions inside the independent
    # checker. The public-link checker also checks its full library API.
    checked = json.loads(run(*checker, path if api else named))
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

    root = ROOT / "proofs/limits/public"
    check_roundtrip("limits", [], root / "program.json", root / "evidence.json", root / "api.json")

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
    for folder in ["lambda", "trees", "fundamentals", "simplification", "limits", "authored"]:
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
