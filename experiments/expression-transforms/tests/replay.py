"""Rebuild receipts in a disposable producer process, then run isolated replay."""
import argparse
import json
import os
from pathlib import Path
import platform
import shutil
from statistics import median
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent.parent
CHECK = ROOT / ".lake/build/bin/svr-check"
FIX = ROOT / "proofs/replay"
LAW = ROOT / "proofs/simplify_law"
SOURCE = ROOT / "programs/expressions/src/simplifier.rs"
RULE = "svr.runtime.simplify.correct/v1"
FOUNDATION = {"propext", "Quot.sound", "Classical.choice"}
CONTROLS = ("single", "polynomial")
BENCHMARKS = ("single", "addition", "product", "polynomial")


def require(ok, msg):
    if not ok:
        raise AssertionError(msg)


def call(args, **kwargs):
    return subprocess.run(args, check=True, timeout=180, **kwargs)


def nodes(t):
    return 1 if t[0] in ("v", "c") else 1 + nodes(t[1]) + nodes(t[2])


def prepare(work, replay_only, cases):
    call([CHECK, "goals", work])
    claims = [work / f"{name}.claim.json" for name in cases]
    # Compare the verifier's statements. Different valid derivations of
    # those statements can be proposed by an improved producer.
    for claim in claims:
        require(json.loads(claim.read_text()) == json.loads((FIX / claim.name).read_text()),
                f"changed claim {claim.name}")
    if replay_only:
        for name in cases:
            for route in ("run", "rewrite"):
                file = f"{name}.{route}.json"
                shutil.copyfile(FIX / file, work / file)
    else:
        producer = work / "proof-producer"
        shutil.copy2(ROOT.parent / "target/debug/expression-search", producer)
        call([producer, work, *claims], cwd=work)
        producer.unlink()


def replay(work, route, claim, cert, source=SOURCE, expected=None):
    cmd = [CHECK, route, *([] if route == "rewrite" else [source]), claim, cert]
    env = dict(os.environ, PATH=str(work))
    start = time.perf_counter_ns()
    result = subprocess.run(cmd, env=env, cwd=work, capture_output=True, timeout=90)
    elapsed = time.perf_counter_ns() - start
    require(result.returncode in (0, 1), (cmd, result.returncode, result.stderr))
    reply = json.loads(result.stdout)
    if expected is None:
        require(result.returncode == 0 and reply.get("ok") is True, (cmd, reply))
        require(reply["name"] == json.loads(claim.read_text())["name"], reply)
        require(set(reply["axioms"]) <= FOUNDATION, reply)
        require(reply["dependencies"] == (["Int.add_zero"] if route == "rewrite" else [RULE]), reply)
        return reply["check_ns"], elapsed, reply["axioms"]
    phase, detail = expected
    require(result.returncode == 1 and reply.get("ok") is False, (cmd, reply))
    require(reply["phase"] == phase and detail in reply["message"], (expected, reply))
    print("rejected", phase, reply["message"])


def negatives(work):
    c = work / "single.claim.json"
    r = work / "single.run.json"
    p = work / "single.rewrite.json"
    bad = work / "bad.json"

    def mutate(original, path, value):
        data = json.loads(original.read_text())
        obj = data
        for k in path[:-1]:
            obj = obj[k]
        obj[path[-1]] = value
        bad.write_text(json.dumps(data))
        return bad

    replay(work, "without-correct", c, r, expected=("dependency", "missing implementation"))
    for idx, value, phase, msg in [
        (1, "similar-name", "dependency", "missing implementation"),
        (2, ["+", ["v", 1], ["c", 0]], "reification", "original left side"),
        (3, ["c", 0], "execution", "differs from execution"),
        (3, ["+", ["c", 0], ["v", 0]], "execution", "differs from execution"),
        (4, 1, "execution", "insufficient depth"),
        (2, ["c", 2**63], "representation", "outside i64"),
        (2, ["v", 2**64], "representation", "64-bit usize"),
    ]:
        replay(work, "run", c, mutate(r, [idx], value), expected=(phase, msg))
    swapped = mutate(c, ["target"], ["const", "True", []])
    replay(work, "run", swapped, r, expected=("target", "expected environment"))
    replay(work, "rewrite", swapped, p, expected=("conclusion", "target mismatch"))
    different = mutate(c, ["target", 2, 2, 2], ["app", ["const", "Int.ofNat", []],
                                                ["const", "Nat.zero", []]])
    replay(work, "run", different, r, expected=("target", "right side"))
    changed = work / "changed.rs"
    changed.write_text(SOURCE.read_text().replace("Const(0) => x,", "Const(0) => Const(0),"))
    require(changed.read_bytes() != SOURCE.read_bytes(), "mutation missed source")
    replay(work, "run", c, r, changed, ("source", "differs from the checked program"))
    # Alaya tests malformed rewrite instructions. This consumer still
    # has to reject a valid certificate paired with a different target.


def measure(work, samples):
    results = {}
    for name in BENCHMARKS:
        claim = work / f"{name}.claim.json"
        receipt = json.loads((work / f"{name}.run.json").read_text())
        row = {"input_nodes": nodes(receipt[2]), "output_nodes": nodes(receipt[3]),
               "call_depth": receipt[4], "claim_bytes": claim.stat().st_size}
        results[name] = row
        for i in range(samples):
            for route in (("run", "rewrite") if i % 2 else ("rewrite", "run")):
                cert = work / f"{name}.{route}.json"
                t, wall, axioms = replay(work, route, claim, cert)
                data = row.setdefault(route, {"bytes": cert.stat().st_size, "check_ns": [],
                                              "process_ns": [], "axioms": sorted(axioms)})
                data["check_ns"].append(t)
                data["process_ns"].append(wall)
        for route in ("rewrite", "run"):
            data = row[route]
            print(name, route, row["input_nodes"], data["bytes"],
                  round(median(data["check_ns"]) / 1e6, 2), "ms")
    return results


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--replay-only", action="store_true")
    parser.add_argument("--samples", type=int, help="measure all workload sizes")
    parser.add_argument("--record", type=Path)
    opts = parser.parse_args()
    if opts.samples is not None and opts.samples < 1:
        parser.error("--samples must be positive")
    require("LEAN_PATH" in os.environ and "LEAN_SYSROOT" in os.environ, "use lake env")
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        measure_all = opts.samples is not None or opts.record is not None
        prepare(work, opts.replay_only, BENCHMARKS if measure_all else CONTROLS)
        if measure_all:
            results = measure(work, opts.samples or 1)
        else:
            for name in CONTROLS:
                for route in ("run", "rewrite"):
                    replay(work, route, work / f"{name}.claim.json", work / f"{name}.{route}.json")
            print("Checked both replay routes on the minimal and polynomial claims")
        negatives(work)
    if opts.record:
        result = {"system": platform.system(), "arch": platform.machine(),
                  "toolchain": (ROOT.parent.parent / "lean-toolchain").read_text().strip(),
                  "author_file": "../../examples/laws/src/simplify_law.rs",
                  "author_bytes": (ROOT / "../../examples/laws/src/simplify_law.rs").stat().st_size,
                  "shared_proof_ir_bytes": (LAW / "program.json").stat().st_size,
                  "shared_model_source_bytes": (LAW / "proof.rs").stat().st_size,
                  "helper": {
                      "author_file": "../../examples/laws/src/smart_add.rs",
                      "author_bytes": (ROOT / "../../examples/laws/src/smart_add.rs").stat().st_size,
                      "ir_bytes": (ROOT / "proofs/smart_add/program.json").stat().st_size,
                      "source_bytes": (ROOT / "proofs/smart_add/proof.rs").stat().st_size,
                  },
                  "results": results}
        opts.record.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
