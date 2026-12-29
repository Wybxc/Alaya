"""Optional comparisons with the same fixed goals and different proof structure."""
import json
from pathlib import Path
import shutil
import tempfile

from tests.integration.laws.books import CHECK, ELAB, ROOT, run

LINK = ROOT / "tests/.lake/build/bin/svr-link"
CLIENT = ROOT / "examples/limits/client/src"
API = ROOT / "tests/integration/limits/proofs/public/api.json"


def compare(tmp, name, profile, reference):
    flags = ("--profile", profile)
    basis = tmp / "basis.json"
    basis.write_text(run(CHECK, *flags, "catalog"))
    ir = tmp / "candidate.json"
    ir.write_text(run(ELAB, basis, ROOT / "tests/integration/laws/corpus" / name))
    wanted = json.loads((ROOT / reference).read_text())["programs"][0][1]
    [(_, actual, _)] = json.loads(ir.read_text())["programs"]
    if wanted != actual:
        raise AssertionError(f"changed declaration in {name}")
    # The same ordered proof must also be recovered from canonical text.
    text = tmp / "proof.rs"
    text.write_text(run(CHECK, *flags, "closed-source", ir))
    run(CHECK, *flags, "check-closed", ir, text)


def repack(tmp):
    # Both variants establish the fixed existential relation. Neither new
    # logical witness is an operand returned by either Rust call.
    basis = tmp / "profile.json"
    basis.write_text(run(LINK, "catalog"))
    ir = tmp / "repack.json"
    ir.write_text(run(ELAB, basis, ROOT / "tests/integration/laws/corpus/three/repack.rs", "--api", API))
    book = json.loads(ir.read_text())
    code = book["programs"][0][2]
    while "local" not in code:
        code = next(iter(code.values()))[-1]
    _, law, _, tail = code["local"]
    site, fact, _, _, rest = tail.pop("unpack")
    tail["invoke"] = [site, fact, [law["id"], [], []], ["auto", "linked", []], rest]
    shadow = tmp / "shadow.json"
    shadow.write_text(json.dumps(book))
    for program in (ir, shadow):
        text = json.loads(run(LINK, "client-source", API, program))
        program.with_suffix(".proof.rs").write_text(text)
    shutil.copyfile(API, tmp / API.name)
    shutil.copyfile(ROOT / "tests/integration/limits/Repack.lean", tmp / "Repack.lean")
    run("lean", tmp / "Repack.lean")
    for program, why in [(ir, "expected pure steps"), (shadow, "unexpected fresh witness")]:
        run(LINK, "verify-closed", API, program, program.with_suffix(".proof.rs"),
            CLIENT / "consumer.rs", CLIENT / "lib.rs", reject=why)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="comparisons-") as directory:
        folder = Path(directory)
        repack(folder)
        compare(folder, "simplifier/named.rs", "simplify", "experiments/expression-transforms/proofs/simplify_law/program.json")
        compare(folder, "substitution/judgments.rs", "stlc", "tests/integration/laws/typing/transport.json")
    print("Checked alternative proof presentations and fresh logical witnesses")
