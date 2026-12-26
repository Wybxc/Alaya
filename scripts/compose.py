"""Generate actual Rust executions and replay each in a new Lean process."""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CHECK = ROOT / ".lake/build/bin/svr-check"
FIX = ROOT / "proofs/composition"
NAMES = ["copy", "capture", "unused"]
ALLOW = ["svr.transform.substitute.correct/v1", "svr.runtime.simplify.correct/v1"]


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def prepare(work, replay_only):
    subprocess.run([CHECK, "compose-goals", work], check=True, timeout=30)
    claims = sorted(work.glob("*.claim.json"))
    require({p.name for p in claims} == {f"{n}.claim.json" for n in NAMES}, claims)
    if replay_only:
        for n in NAMES:
            shutil.copyfile(FIX / f"{n}.compose.json", work / f"{n}.compose.json")
    else:
        tool = work / "producer"
        shutil.copy2(ROOT / "target/debug/svr-search", tool)
        subprocess.run([tool, work, *claims], check=True, cwd=work, timeout=60)
        tool.unlink()
    for name in NAMES:
        for suffix in ["claim", "compose"]:
            file = work / f"{name}.{suffix}.json"
            require(file.read_bytes() == (FIX / file.name).read_bytes(), f"stale {file.name}")
    for crate in ["transform", "runtime"]:
        src = Path("crates") / crate / "src"
        shutil.copytree(ROOT / src, work / src)
    require(not (work / "producer").exists(), "producer left behind")


def replay(work, claim, receipt, reject=None, mode="compose"):
    c, r = work / "request.json", work / "receipt.json"
    c.write_text(json.dumps(claim))
    r.write_text(json.dumps(receipt))
    p = subprocess.run([CHECK, mode, work, c, r], cwd=work, env=dict(os.environ, PATH=str(work)),
                       text=True, capture_output=True, timeout=90)
    require(p.returncode in [0, 1], (p.returncode, p.stderr[:300]))
    report = json.loads(p.stdout)
    if reject:
        require(p.returncode == 1 and report["ok"] is False and reject in report["diagnostic"],
                (reject, report))
        print("rejected", report["diagnostic"])
    else:
        require(p.returncode == 0 and report["ok"] and report["name"] == claim["name"], report)
        require(report["dependencies"] == ALLOW, report)
        require(set(report["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}, report)
        print("verified", claim["name"], "depths", *receipt[-2:])


def pair(work, name):
    def read(suffix):
        return json.loads((work / f"{name}.{suffix}.json").read_text())
    return read("claim"), read("compose")


def regressions(work):
    c, r = pair(work, "copy")
    replay(work, c, r, "dependency: missing Svr.Substitution.correct", "without-subst")
    replay(work, c, r, "dependency: missing Svr.Owned.correct", "without-simplify")
    replay(work, {**c, "allowed": ALLOW[1:]}, r, "permission:")
    replay(work, {**c, "target": ["const", "True", []]}, r, "reification:")
    replay(work, {**c, "target": ["app", ["lam", ["prop"], ["var", 0]], c["target"]]},
           r, "reification:")
    for index, value, message in [
        (0, "svr/compose/2", "protocol:"),
        (1, ALLOW[::-1], "permission:"),
        (3, 2**64, "representation:"),
        (4, ["c", 2**63], "representation:"),
        (5, r[6], "substitution: wrong intermediate"),
        (7, r[7] - 1, "substitution: exhausted"),
        (8, r[8] - 1, "simplification: exhausted"),
    ]:
        altered = deepcopy(r)
        altered[index] = value
        replay(work, c, altered, message)
    padded = deepcopy(r)
    padded[5] = ["+", r[5], ["c", 0]]
    padded[8] += 1
    replay(work, c, padded, "substitution: wrong intermediate")
    # Reify a different right-hand side in both files. The second
    # execution must fail even though both endpoint comparisons agree.
    wrong, q = deepcopy(r), deepcopy(c)
    wrong[6] = ["v", 0]
    q["target"][2][2][2] = ["app", ["var", 0], ["const", "Nat.zero", []]]
    replay(work, q, wrong, "simplification: wrong result")
    capture, bad = pair(work, "capture")
    require(bad[3] == 1, "expected collision at zero")
    bad[3] = 0
    replay(work, capture, bad, "reification:")
    for path, before, after in [("transform/src/lib.rs", "i == slot", "i != slot"),
                                ("runtime/src/simplifier.rs", "Const(0) => x", "Const(0) => y"),
                                ("runtime/src/lib.rs", "pub mod", "mod")]:
        source = work / "crates" / path
        saved = source.read_text()
        require(saved.count(before) == 1, "missing source mutation")
        source.write_text(saved.replace(before, after))
        replay(work, c, r, f"source: mismatch in {path}")
        source.write_text(saved)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--replay-only", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        prepare(base, args.replay_only)
        for name in NAMES:
            replay(base, *pair(base, name))
        regressions(base)


if __name__ == "__main__":
    main()
