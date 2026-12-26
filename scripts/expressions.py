"""Check the named proof syntax against saved obligations in fresh processes."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "out/expressions"
CHECK = ROOT / ".lake/build/bin/svr-proof"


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


def check_roundtrip(folder, profile, program, evidence):
    quoted = json.loads(run(CHECK, "quote", evidence))
    closed = json.loads(run(CHECK, "elaborate", write(folder + ".named.json", quoted)))
    if closed != json.loads(evidence.read_text()):
        raise AssertionError(f"{folder}: quotation changed the derivation")
    path = write(folder + ".replayed.json", closed)
    checked = json.loads(run(CHECK, *profile, "check", program, path))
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


if __name__ == "__main__":
    main()
