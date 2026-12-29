import Laws.Math.Profile
import Alaya.Language.Checking.Module

/-! Nested data cases, multiple recursive fields and a changed
environment. Only explicit evidence is available to this module. -/
namespace InductionBook
open Alaya.Language Laws.Math.Expressions
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

run_meta do
  let _ ← explicitBook {basis := Standard.profile}
    (include_str "../../../target/alaya/books/induction.json") `InductionBook.Checked
  let _ ← explicitBook {basis := Laws.Math.profile}
    (include_str "../../../target/alaya/books/expression-induction.json") `InductionBook.Expressions

theorem filter_length_le (A : Type) (keep : A → Bool) (xs : List A) :
    Nat.le (xs.filter keep).length xs.length :=
  Checked.filter_length_le A keep xs

theorem eval_subst (e : Expr) (s : Nat → Expr) (env : Nat → Int) :
    (e.subst s).eval env = e.eval (fun i => (s i).eval env) :=
  Expressions.eval_subst e s env

run_meta Alaya.Language.audit [``filter_length_le, ``eval_subst,
  ``Checked.filter_length_le.accounted, ``Expressions.eval_subst.accounted,
  ``Checked.filter_length_le.complete, ``Expressions.eval_subst.complete]

end InductionBook
