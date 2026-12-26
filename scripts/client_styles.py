"""Use only a separately fixed public header to check the client styles."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from expressions import LINK, ROOT, run
from m4 import check_direct
from witness import ELAB, require

OUT = ROOT / "out/styles/three"
SRC = ROOT / "crates/limit-client/src"
FIX = ROOT / "proofs/limits"
API = FIX / "public/api.json"
PROFILE = OUT / "basis.json"
BOTH = {"limits::maximum", "limits::through"}
DIRECT = BOTH | {"Int.le_trans", "Int.le_refl", "proof.cut", "proof.obtain"}


def save(name, text):
    path = OUT / name
    path.write_text(text)
    return path


def plan(ir):
    name = ir.stem + ".jobs.json"
    return save(name, run(LINK, "client", API, ir))


def closed(ir, reject=None):
    text = run(LINK, "client-source", API, ir, reject=reject)
    if reject is None:
        return save(ir.stem + ".proof.rs", json.loads(text))


def replay(ir, proof, *, wire=False, reject=None):
    with tempfile.TemporaryDirectory(prefix="three-") as temp:
        for item in (API, ir, proof, SRC / "consumer.rs", SRC / "lib.rs"):
            shutil.copyfile(item, Path(temp) / item.name)
        cmd = "verify" if wire else "verify-closed"
        p = subprocess.run([LINK, cmd, API.name, ir.name, proof.name, "consumer.rs", "lib.rs"],
                           capture_output=True, text=True, cwd=temp,
                           env=dict(os.environ, PATH=temp), timeout=600)
    data = json.loads(p.stdout)
    if reject is not None:
        require(p.returncode == 1 and data["ok"] is False and reject in data["diagnostic"],
                (ir, reject, p.returncode, str(data)[:360]))
        print("rejected", ir.stem, reject)
        return
    require(p.returncode == 0 and data["ok"], (ir, p.returncode, str(data)[:360]))
    return data["theorems"]


def statements(jobs):
    return [p["claim"]["target"] for p in json.loads(jobs.read_text())["plans"]]


def headers(ir):
    book = json.loads(ir.read_text())
    return book["exports"], [p[1] for p in book["programs"]]


def check(entries, rustc):
    OUT.mkdir(parents=True, exist_ok=True)
    PROFILE.write_text(run(LINK, "catalog"))
    goals = statements(plan(FIX / "client/program.json"))
    reference = headers(FIX / "direct/program.json")
    for source, mode in entries:
        run("rustfmt", "--check", "--edition", "2024", source)
        rustc(source, OUT)
        name = source.stem
        ir = save(name + ".json", run(ELAB, PROFILE, source, "--api", API))
        jobs = plan(ir)
        plans = json.loads(jobs.read_text())["plans"]
        require(statements(jobs) == goals, f"{name} changed a client theorem")
        if mode != "legacy":
            require(headers(ir) == reference, f"{name} changed its signature or exports")
        if mode == "legacy":
            require(ir.read_bytes() == (FIX / "client/program.json").read_bytes(), "different legacy IR")
            result = replay(ir, FIX / "client/evidence.json", wire=True)
            require(BOTH <= set(result[0]["dependencies"]), "unused public export")
        elif mode == "logical":
            logical_only(ir)
            continue
        elif mode == "search":
            closed(ir, "unfilled hole")
            answer = save(name + ".answer.json", run(ROOT / "target/debug/svr-solve", jobs))
            result = replay(ir, answer, wire=True)
        else:
            require(mode == "closed", mode)
            proof = closed(ir)
            if name == "direct":
                check_direct(plans, False)
                require(ir.read_bytes() == (FIX / "direct/program.json").read_bytes()
                        and proof.read_bytes() == (FIX / "direct/proof.rs").read_bytes(),
                        "staged proof changed")
            result = replay(ir, proof)
        if mode == "closed":
            require(set(result[0]["dependencies"]) == DIRECT, (name, result[0]["dependencies"]))
        count = {"proofs": 7, "direct": 8, "separate": 10, "claims": 10, "hole": 10}[name]
        require(result[0]["required"] == count, (name, result))
        print("three", name, mode, [t["required"] for t in result])
    compare_hole()
    controls()


def compare_hole():
    def jobs(name):
        return json.loads((OUT / (name + ".jobs.json")).read_text())["plans"]

    # Remove only what a hole can change, then compare the entire two plans.
    annotated = jobs("claims")
    opened = jobs("hole")
    holes = [i for i, j in enumerate(opened[0]["jobs"]) if "assigned" not in j]
    require(holes == [5], holes)
    old, new = (p[0]["jobs"][5] for p in (annotated, opened))
    require(new["role"] == "hole" and old["role"] == "line0"
            and new["claim"]["name"] == old["claim"]["name"] + "/hole0"
            and set(new["claim"]["allowed"]) <= set(old["claim"]["allowed"]), "permission drift")
    del old["assigned"]
    for job in [old, new]:
        del job["role"], job["claim"]["allowed"], job["claim"]["name"]
    require(annotated == opened, "a local hole changed the continuation")


def logical_only(ir):
    # Use the same local function first as an expression, then as an
    # invocation. Both bind index zero. Neither is the second Rust call.
    artifact = closed(ir)
    book = json.loads(ir.read_text())
    cur = book["programs"][0][2]
    while "local" not in cur:
        cur = next(iter(cur.values()))[-1]
    _, law, _, tail = cur["local"]
    site, fact, _, _, rest = tail.pop("unpack")
    require(law["id"].endswith("::repack") and rest["ret"][1] == ["var", 0], "wrong witness")
    tail["invoke"] = [site, fact, [law["id"], [], []], ["auto", "linked", []], rest]
    changed = save("shadow.json", json.dumps(book))
    other = closed(changed)
    shutil.copyfile(API, OUT / API.name)
    shutil.copyfile(ROOT / "scripts/Repack.lean", OUT / "Repack.lean")
    log = run("lean", OUT / "Repack.lean", timeout=600)
    require("Repack.package" in log and "Repack.invocation" in log
            and "sorryAx" not in log and "PANIC at" not in log, log[:300])
    replay(ir, artifact, reject="trace: expected pure steps")
    replay(changed, other, reject="trace: unexpected fresh witness")


def controls():
    source = (SRC / "direct.rs").read_text()

    def change(label, old, new, reject=None, text=source):
        require(text.count(old) == 1, old)
        path = save(label + ".rs", text.replace(old, new))
        data = run(ELAB, PROFILE, path, "--api", API, reject=reject)
        if reject is None:
            return save(label + ".json", data)

    change("forward", "let (top,", "let stolen: proof!(mid <= c) = mid_top; let (top,",
           "unknown local evidence mid_top")
    change("no_witness", "let (mid,", "let (_,", "expected an immutable binding")
    # Even with no premises there is a direct callee to authorize.
    for label, mask in [("empty", ""), ("other", "limits::through"), ("allowed", "limits::maximum")]:
        ir = change(label, "let (mid,", f"#[using({mask})] let (mid,")
        if label == "allowed":
            replay(ir, closed(ir))
        else:
            closed(ir, "permission: public call limits::maximum is not allowed")
    denied = change("denied", "let ab =", "#[using(a_mid, b_mid, mid_top)] let ab =")
    closed(denied, "rule limits::through is not allowed")
    wrong = change("row", "b <= mid => b_mid;", "b <= mid => a_mid;",
                   text=(ROOT / "corpus/three/claims.rs").read_text())
    replay(wrong, closed(wrong), reject="line0 / conclusion: target mismatch")

    def skipped(label, goal):
        return change(label, "let yy = Int::le_refl(y);",
                      f"let (_, yy): proof!({goal} && y <= y) = (xy, Int::le_refl(y));")

    valid = skipped("skip", "x <= y")
    replay(valid, closed(valid))
    invalid = skipped("invalid", "y <= y")
    replay(invalid, closed(invalid), reject="upper_pair/assert / conclusion: target mismatch")
