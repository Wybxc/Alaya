"""Induction at the same two statements as the earlier proof programs."""
import json
import subprocess

from expressions import CHECK, ROOT, run
from witness import ELAB, HOST, direct, require

OUT = ROOT / "out/induction"
SOURCE = ROOT / "crates/examples/src/induction.rs"
FROZEN = ROOT / "proofs/induction/program.json"
TEXT = SOURCE.read_text()
PROFILE = OUT / "profile.json"


def lower(name, text, reject=None):
    path = OUT / (name + ".rs")
    path.write_text(text)
    raw = run(ELAB, PROFILE, path, reject=reject)
    if reject is None:
        program = OUT / (name + ".json")
        program.write_text(raw)
        return program


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    PROFILE.write_text(run(CHECK, "catalog"))
    subprocess.run(["rustfmt", "--check", "--edition", "2024", SOURCE], check=True)
    source = lower("source", TEXT)
    require(run(HOST, PROFILE, "induction") == FROZEN.read_text() == source.read_text(),
            "staging differs from installed induction proofs")
    reference = json.loads((ROOT / "proofs/fundamentals/program.json").read_text())
    old = [p[1] for p in reference["programs"][3:5]]
    laws = [dict(p, id=p["id"].replace("fundamentals::", "induction::")) for p in old]
    require([p[1] for p in json.loads(source.read_text())["programs"]] == laws, "different statements")
    # Here the decreasing argument follows the gap, unlike eval_with.
    tail = "filter_length_le(keep, tail)"
    forwarded = lower("forward", TEXT.replace(tail, "filter_length_le(.., tail)"))
    require(forwarded.read_bytes() == source.read_bytes(), "forwarding changed the filter proof")
    lower("hidden", TEXT.replace(tail, "filter_length_le(keep, ..)"),
          "keep the decreasing argument outside ..")
    plans = json.loads(run(CHECK, "plan", source))["plans"]
    require(all("assigned" in j for p in plans for j in p["jobs"]), "implicit solver request")
    report = direct(source)
    require([p["required"] for p in report] == [14, 17], "changed coverage")
    require({"List.induction", "Bool.induction", "Nat.succ_le_succ", "Nat.le_step"} <=
            set(report[0]["dependencies"]), "lost the case split or arithmetic steps")
    require({"Expr.induction", "Expr.eval_add", "Expr.eval_mul"} <=
            set(report[1]["dependencies"]), "lost expression induction")
    print("nested filter and simultaneous child proofs checked without search")
    lower("cross_arm", TEXT.replace(", excluded)", ", included)"), "unknown local evidence included")
    run(CHECK, "plan", lower("circular", TEXT.replace("eval_subst(x, s, env)", "eval_subst(e, s, env)")),
        reject="decreases: induction::eval_subst")
    run(CHECK, "plan", lower("missing", TEXT[:TEXT.index("            Mul(x, y) =>")] + "        }\n    }\n}\n"),
        reject="coverage: expected all cases")
    run(CHECK, "--without", "Nat.le_step", "plan", source,
        reject="permission: rule Nat.le_step is not allowed")
    eval_only = TEXT[:TEXT.index("    #[decreases(xs)]")] + TEXT[TEXT.index("    #[decreases(e)]"):]
    direct(lower("bad_child", eval_only.replace("left), right)", "left), left)", 1)),
           "target mismatch")


if __name__ == "__main__":
    main()
