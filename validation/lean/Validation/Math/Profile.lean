import Alaya.Language.Basis
import Validation.Math.Expressions

/-! This project extends the ordinary logic profile with its own datatype.
Its constructors and induction principle are available only by selection. -/
namespace Validation.Math
open Alaya Alaya.Language Expressions

def library : Library model := ⟨Standard.connectives model ++ lib.entries⟩

def profile : Basis := { Standard.profile with
  interpretation := "validation/expressions/1"
  env := ⟨types, model, library, ``library, Expressions.rules ++ Standard.available⟩
  families := Standard.profile.families ++ [
    ⟨"Expr", "Expr.induction", [
      ⟨"Const", "Expr.const", 1, []⟩, ⟨"Var", "Expr.var", 1, []⟩,
      ⟨"Add", "Expr.add", 2, [0,1]⟩, ⟨"Mul", "Expr.mul", 2, [0,1]⟩]⟩]
  defaults := Standard.profile.defaults ++ [
    "Expr.subst_const", "Expr.subst_var", "Expr.subst_add", "Expr.subst_mul",
    "Expr.eval_const", "Expr.eval_var", "Expr.eval_add", "Expr.eval_mul",
    "Expr.simplify_const", "Expr.simplify_var", "Expr.simplify_add", "Expr.simplify_mul"] }

end Validation.Math
