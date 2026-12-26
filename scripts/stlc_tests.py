"""Test the STLC book against its actual registered principles."""
from copy import deepcopy
import json
from proof_tests import CHECK, ELAB, SOLVE, ROOT, OUT, change, command, write


def main():
    OUT.mkdir(exist_ok=True, parents=True)
    source = (ROOT / "crates/examples/src/stlc.rs").read_text()
    directory = ROOT / "out/lambda"
    report = json.loads((directory / "report.json").read_text())
    sub, preserve = report["theorems"]
    if (sub["required"], preserve["required"]) != (18, 30):
        raise AssertionError("unexpected proof shape")
    if "lambda::substitution" not in preserve["dependencies"]:
        raise AssertionError("the beta case lost its substitution dependency")
    for theorem in (sub, preserve):
        if theorem["theorem"] in theorem["dependencies"]:
            raise AssertionError("used the target as a rule")
    print("STLC", sub["required"] + preserve["required"], "leaves checked")

    def lower(text):
        return command(ELAB, directory / "profile.json", write("stlc.rs", text))

    def plan(ir, diagnostic=None):
        return command(CHECK, "--profile", "stlc", "plan", write("stlc.json", ir), reject=diagnostic)

    missing = json.loads((directory / "program.json").read_text())
    del missing["programs"][0]
    missing["exports"].remove("lambda::substitution")
    plan(missing, "rule: unknown or ambiguous lambda::substitution")
    plan(lower(change(source, "preservation(f, g, ctx", "preservation(term, g, ctx")), "decreases:")
    plan(lower(change(source, "Argument(y)", "Function(y)")), "coverage: expected exactly one Function")
    # Forget to lift the simultaneous substitution under a lambda.
    capture = lower(change(source, "up(sigma), b);", "sigma, b);"))
    command(SOLVE, write("capture.json", plan(capture)), reject="lambda::substitution/Abs/")
    command(CHECK, "--profile", "stlc", "check", write("capture-program.json", capture),
            directory / "evidence.json", reject="conclusion: target mismatch")
    original = json.loads((directory / "program.json").read_text())
    forged = deepcopy(original)
    # Try to give a constructor pattern the wrong number of fields in the IR.
    forged["programs"][0][2]["eliminate"][2][1][1] = 1
    plan(forged, "pattern: wrong arity for Abs")


if __name__ == "__main__":
    main()
