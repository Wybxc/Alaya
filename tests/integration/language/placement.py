"""Compare Rust equality placement with independent exhaustive enumeration in Lean."""
import json
from pathlib import Path
import subprocess
import tempfile

from tests.support.replay import CHECK, ROOT, ELAB, run, require


def term(t):
    if t[0] == "var":
        return ["b", "a", "f"][t[1]]
    require(t[0] == "app" and t[1][:2] == ["app", ["var", 2]], t)
    return f"f({term(t[1][2])}, {term(t[2])})"


def observe(program):
    """Read the actual assigned equalities, keeping the order of all payloads."""
    [(_, decl, block)] = program["programs"]
    known = dict(decl["requires"])
    [proof] = block["ret"][2][2]
    steps = []
    for _, _, head, _ in proof["lets"]:
        if isinstance(head, dict) and "local_fact" in head:
            source = head["local_fact"]
            eq = known[source]
        elif isinstance(head, dict) and "hole" in head:
            source = "auto()"
            eq = head["hole"]
        else:
            require(head == "congr" or isinstance(head, dict) and "refl" in head, head)
            continue
        require(eq[0] == "app" and eq[1][0] == "app" and eq[1][1][:2] == ["const", "Eq"], eq)
        steps.append([source, [eq[1][2], eq[2]]])
    return steps


def differential(folder, profile):
    # Fully typed lists use the original reader. Here at least one operand
    # needs an expected equality, so the compressed loop is exercised.
    suite = json.loads(run("lean", "--run", ROOT / "tests/integration/language/PlacementOracle.lean"))
    counts = {"none": 0, "one": 0, "many": 0}
    messages = {"none": "no ordered placement in Eq::lift", "many": "ambiguous change in Eq::lift"}
    source = folder / "probe.rs"
    for index, (left, right, args, expected) in enumerate(suite):
        source.write_text(f"""#[alaya::module]
pub mod probe {{
    pub fn congruence<A>(f: fn(A, A) -> A, a: A, b: A,
        ab: proof!(a == b), ba: proof!(b == a)) -> proof!({term(left)} == {term(right)}) {{
        Eq::lift({", ".join(args)})
    }}
}}
""")
        result = subprocess.run([ELAB, profile, source], capture_output=True, text=True,
                                cwd=ROOT, timeout=15)
        if isinstance(expected, str):
            require(result.returncode == 1 and messages[expected] in result.stdout + result.stderr,
                    (index, source.read_text(), expected, result.returncode, result.stderr[:400]))
            counts[expected] += 1
            continue

        require(result.returncode == 0, (index, source.read_text(), result.stderr[:400]))
        assigned = observe(json.loads(result.stdout))
        require(assigned == expected, (index, source.read_text(), assigned, expected))
        # Separate modules keep equal targets from becoming each other's
        # dependencies. Every auto must remain a request for evidence.
        program = folder / f"probe_{index}.json"
        program.write_text(result.stdout)
        [plan] = json.loads(run(CHECK, "plan", program))["plans"]
        targets = [pair for why, pair in expected if why == "auto()"]
        jobs = plan["jobs"]
        require(targets and len(jobs) == len(targets), (plan, targets))
        for job, pair in zip(jobs, targets):
            goal = job["claim"]["target"]
            require(job["role"] == "hole" and "assigned" not in job and
                    goal[0] == "app" and goal[1][0] == "app" and
                    goal[1][1][:2] == ["const", "Eq"] and
                    [goal[1][2], goal[2]] == pair, (job, pair))
        counts["one"] += 1
    require(all(counts.values()), counts)
    print("Rust placements agree with Lean enumeration", counts)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="placement-", dir=ROOT / "target") as directory:
        output = Path(directory)
        catalog = output / "catalog.json"
        catalog.write_text(run(CHECK, "catalog"))
        differential(output, catalog)
