"""Check the actual shared M2 induction without sharing a solver process."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

from expressions import CHECK, ROOT, run
from simplifier import FLAGS, SOURCE, dependencies
from witness import ELAB, HOST, require

OUT = ROOT / "out/closed"
FIX = ROOT / "fixtures/m2"
PROFILE = OUT / "profile.json"


def write(name, data):
    path = OUT / name
    path.write_text(data)
    return path


def exact(name, data):
    require(data.encode() == (FIX / name).read_bytes(), "stale M2 file " + name)
    return write(name, data)


def closed_process(label, program, evidence=None, *, flags=(), whole=False,
                   reject=None, command="check-closed"):
    # Supply only the fixed inputs. No solver, profile file, JSON receipt or
    # binary from the producer is present in this directory or on PATH.
    with tempfile.TemporaryDirectory() as directory:
        here = Path(directory)
        (here / "program.json").write_bytes(program.read_bytes())
        args = [CHECK, *flags, command]
        if whole:
            args.append("--module")
        args.append("program.json")
        if evidence:
            (here / "proof.rs").write_bytes(evidence.read_bytes())
            args.append("proof.rs")
        checked = subprocess.run(args, cwd=here, env=dict(os.environ, PATH=directory),
                                 timeout=240, text=True, capture_output=True)
    if reject is not None:
        require(checked.returncode == 1 and reject in checked.stdout + checked.stderr,
                (label, checked.returncode, checked.stdout[:250], checked.stderr[:250]))
        print("rejected", label, reject)
        return
    require(checked.returncode == 0, (label, checked.stdout[:250], checked.stderr[:250]))
    if command == "closed-source":
        return checked.stdout
    result = json.loads(checked.stdout)
    require(result["ok"], "failed to publish the replayed theorem")
    return result


def isolated(label, program, evidence=None, *, reject=None, command="check-closed"):
    result = closed_process(label, program, evidence, flags=FLAGS, command=command, reject=reject)
    if isinstance(result, dict):
        dependencies("simplify_law", result["theorems"])
    return result


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    PROFILE.write_text(run(CHECK, *FLAGS, "catalog"))
    program = exact("explicit.program.json", run(ELAB, PROFILE, SOURCE))
    require(run(HOST, PROFILE, "simplify_law") == program.read_text(), "stale embedded induction")
    ir = json.loads(program.read_text())
    old = json.loads((FIX / "law.program.json").read_text())
    require(ir["programs"][0][1] == old["programs"][0][1] and ir["exports"] == old["exports"],
            "the new author script changed the contract")
    source = exact("explicit.proof.rs", isolated("generate", program, command="closed-source"))
    expressions = write("expressions.json", run(CHECK, "read-source", source))
    evidence = exact("explicit.evidence.json", run(CHECK, "elaborate", expressions))
    require(run(CHECK, "source", evidence) == source.read_text(), "lossy reprinting")
    baseline = ("--profile", "simplify-baseline")
    require(run(CHECK, *baseline, "catalog") == PROFILE.read_text() and
            run(CHECK, *baseline, "plan", program) == run(CHECK, *FLAGS, "plan", program) and
            run(CHECK, *baseline, "closed-source", program) == source.read_text(),
            "changing only the theorem provider changed the public interface or evidence")
    good = isolated("check", program, source)
    print("all sixteen shared obligations replayed from canonical Rust with no solver")

    # Both proof terms work. Only the one fixed by this author is acceptable.
    original = SOURCE.read_text()
    double = original.replace("=> Expr::eval_smartAdd();",
                              "=> Eq::symm(Eq::symm(Expr::eval_smartAdd()));")
    other = write("double.json", run(ELAB, PROFILE, write("double.rs", double)))
    extra = write("double.proof.rs", run(CHECK, *FLAGS, "closed-source", other))
    require(extra.read_bytes() != source.read_bytes(), "lost the author's two symmetry steps")
    require(isolated("double", other, extra) == good, "local replacement changed the interface")
    isolated("different valid proof", program, extra, reject="supplied text differs")
    isolated("ordinary source control", program, extra, command="check-source",
             reject="supplied proof differs from authored expression")
    isolated("per-branch legacy answer", program, FIX / "law.proof.rs", reject="supplied text differs")
    isolated("implicit program", FIX / "law.program.json", FIX / "law.proof.rs", reject="unfilled hole")
    holes = write("leaves.json", run(ELAB, PROFILE, ROOT / "corpus/simplifier/leaves.rs"))
    isolated("explicit request", holes, command="closed-source", reject="unfilled hole")
    isolated("unrelated helpers", ROOT / "proofs/functions/program.json", command="closed-source",
             reject="expected exactly one program")

    def change(name, new_rule):
        raw = program.read_text().replace('"Expr.simplify_const"', json.dumps(new_rule), 1)
        require(raw != program.read_text(), "stale constructor mutation")
        return write(name + ".json", raw)

    # Keep program and evidence mutually consistent, but make both wrong.
    broken = change("wrong", "Expr.simplify_var")
    bad_source = write("wrong.proof.rs", run(CHECK, *FLAGS, "closed-source", broken))
    isolated("matching but ill-typed", broken, bad_source, reject="expected Nat, got Int")
    isolated("rule outside the catalog", change("policy", "Int.add_zero"),
             command="closed-source", reject="rule Int.add_zero is not allowed")


if __name__ == "__main__":
    main()
