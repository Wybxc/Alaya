"""Check the concrete rule set used by the four universal proof branches."""
import json
from pathlib import Path

base = Path(__file__).resolve().parents[1] / "out/simplification"
report = json.loads((base / "report.json").read_text())
law, = report["theorems"]
if not report["ok"] or law["theorem"] != "simplification::eval_simplify":
    raise AssertionError("wrong model statement")
expected = {"proof.cut", "Expr.induction", "Expr.eval_smartAdd",
            "Expr.simplify_const", "Expr.simplify_var", "Expr.simplify_add", "Expr.simplify_mul",
            "Expr.eval_const", "Expr.eval_var", "Expr.eval_add", "Expr.eval_mul"}
used = set(law["dependencies"])
if law["required"] != 4 or used - expected or "Expr.induction" not in used or "Expr.eval_smartAdd" not in used:
    raise AssertionError(law)
print("checked", law["theorem"], sorted(used))
