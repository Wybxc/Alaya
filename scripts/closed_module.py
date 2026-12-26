"""Rebuild fixed derivations for each declaration and recheck the resulting file."""
import json

from closed import closed_process
from expressions import CHECK, QUOTE, ROOT, run
from functions import FLAGS
from recursion import same_dependencies
from styles import rustc
from witness import ELAB, require

OUT = ROOT / "out/closed_module"
FUN = ROOT / "crates/examples/src/functions.rs"
REV = ROOT / "corpus/recursion/at_use.rs"


def write(name, text):
    path = OUT / name
    path.write_text(text)
    return path


def proof(label, program, flags=(), reject=None):
    text = closed_process(label, program, command="closed-source", whole=True, flags=flags, reject=reject)
    if text is not None:
        return write(label + ".rs", text)


def replay(label, program, text, flags=(), reject=None):
    return closed_process(label, program, text, flags=flags, whole=True, reject=reject)


def check(label, path, frozen, flags=()):
    profile = write(label + ".profile.json", run(CHECK, *flags, "catalog"))
    rustc(path, OUT)
    ir = write(label + ".json", run(ELAB, profile, path))
    require(ir.read_bytes() == frozen.read_bytes(), "changed input program")
    text = proof(label, ir, flags)
    rustc(text, OUT)
    jobs = write(label + ".jobs.json", run(CHECK, *flags, "plan", ir))
    terms = write(label + ".terms.json", run(CHECK, "read-source", text))
    require(json.loads(run(QUOTE, "parse", jobs, text)) == json.loads(terms.read_text()),
            "the Rust and Lean canonical evidence readers disagree")
    evidence = write(label + ".answers.json", run(CHECK, "elaborate", terms))
    expected = [[job["claim"]["name"], job["assigned"]]
                for plan in json.loads(jobs.read_text())["plans"] for job in plan["jobs"]]
    require(json.loads(evidence.read_text())["answers"] == expected, "wrong assignment or order")
    require(run(CHECK, "source", evidence) == text.read_text(), "lossy evidence printing")
    report = replay(label, ir, text, flags)
    require(sum(t["required"] for t in report["theorems"]) == len(expected), "missing obligation")
    print(label, len(expected), "fixed jobs", text.stat().st_size, "canonical bytes")
    return profile, ir, text, report


def functions():
    profile, ir, text, report = check("functions", FUN, ROOT / "proofs/functions/program.json", FLAGS)
    require([x["required"] for x in report["theorems"]] == [1, 1, 1, 3, 6], report)
    # Restoring the same-target rule makes the first program invalid.
    proof("direct alias", ir, reject="direct goal alias Eq.trans")
    original = FUN.read_text()

    def variant(label, old, new):
        require(original.count(old) == 1, old)
        path = write(label + "_input.rs", original.replace(old, new))
        return write(label + ".json", run(ELAB, profile, path))

    # Keep every statement. Add two real steps to the first program.
    trans = "Eq::trans(ab, bc)"
    double = variant("double", trans, f"Eq::symm(Eq::symm({trans}))")
    other = proof("double", double, FLAGS)
    require(other.read_bytes() != text.read_bytes(), "the changed proof disappeared")
    require(replay("double", double, other, FLAGS) == report, "changed outer interface")
    replay("other proof", ir, other, FLAGS, "supplied text differs")
    # Unused assertions and wrong evidence late in the file still matter.
    hole = variant("unused", "let hs = step(a, ha);",
                   "let unused: proof!(r(a)) = auto(); let hs = step(a, ha);")
    proof("unused auto", hole, FLAGS, "unfilled hole")
    wrong = variant("wrong", "(a, hs)", "(a, ha)")
    bad = proof("wrong", wrong, FLAGS)
    replay("wrong conclusion", wrong, bad, FLAGS, "target mismatch")
    narrowed = (*FLAGS, "--without", "Int.next_le_of_lt")
    removed = "permission: rule Int.next_le_of_lt is not allowed"
    proof("missing premise", ir, narrowed, removed)
    replay("cached permission", ir, text, narrowed, removed)
    run(CHECK, *FLAGS, "--without", "not.a.theorem", "catalog", reject="unknown rule to remove")
    require(run(CHECK, *narrowed, "catalog") ==
            run(CHECK, "--without", "Int.next_le_of_lt", *FLAGS, "catalog"),
            "changing the order of exclusions changed the ceiling")


def reversal():
    _, ir, text, report = check("reversal", REV, ROOT / "proofs/recursion/at_use.json")
    same_dependencies("at_use", report["theorems"])
    require([t["exported"] for t in report["theorems"]] == [True, False, True], report)
    module = json.loads(ir.read_text())
    ps = module["programs"]
    ps[0], ps[1] = ps[1], ps[0]
    reordered = write("reordered.json", json.dumps(module))
    proof("later helper", reordered, reject="append_assoc")
    ps[0], ps[1] = ps[1], ps[0]
    ps.pop(1)
    missing = write("deleted.json", json.dumps(module))
    replay("deleted helper", missing, text, reject="reverse_append")
    prefix, marker, _ = text.read_text().partition('proof!( "structural::reverse_append')
    require(marker and "structural::append_assoc" in prefix, "stale helper boundary")
    truncated = write("truncated.rs", prefix + "}")
    replay("missing evidence", ir, truncated, reject="supplied text differs")


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    functions()
    reversal()


if __name__ == "__main__":
    main()
