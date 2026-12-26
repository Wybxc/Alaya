import Svr.Proof.Module

/-! Nested data cases, multiple recursive fields and a changed
environment. Only explicit evidence is available to this module. -/
namespace InductionBook
open Svr.Proofs Alaya.Examples.Expressions
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

run_meta do
  let result ← explicitBook {basis := Standard.profile}
    (include_str "proofs/induction/program.json") `InductionBook.Checked
  unless result.exports.length == 2 do throwError "missing inductive example"

theorem filter_length_le (A : Type) (keep : A → Bool) (xs : List A) :
    Nat.le (xs.filter keep).length xs.length :=
  Checked.filter_length_le A keep xs

theorem eval_subst (e : Expr) (s : Nat → Expr) (env : Nat → Int) :
    (e.subst s).eval env = e.eval (fun i => (s i).eval env) :=
  Checked.eval_subst e s env

run_meta Svr.audit [``filter_length_le, ``eval_subst,
  ``Checked.filter_length_le.accounted, ``Checked.eval_subst.accounted,
  ``Checked.filter_length_le.complete, ``Checked.eval_subst.complete]
#print axioms filter_length_le
#print axioms eval_subst

end InductionBook
