import Svr.Proof.Beta
import Svr.Proof.Module

/-! The change of environment in the variable case of substitution.
Inspect the actual obligation and require the exact two instructions.
The whole proof is independently installed with search disabled. -/
namespace EnvironmentBook
open Alaya Alaya.Proof Alaya.Examples.Expressions Svr.Proofs
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

run_meta do
  let input : Input := {basis := Standard.profile}
  let text := include_str "proofs/induction/environment.json"
  let [p] := (← readBook text).programs | throwError "expected one proof"
  let .ok tree := plan input p | throwError "invalid proof"
  unless tree.jobs.size == 18 do throwError "wrong number of obligations"
  let some job := tree.jobs[5]? | throwError "missing variable equation"
  let _ ← explicitBook input text `EnvironmentBook.Checked
  Lean.addDecl (.defnDecl {
    name := `EnvironmentBook.bridge, type := Lean.toTypeExpr Obligation,
    value := Lean.toExpr job, levelParams := [], hints := .abbrev, safety := .safe})

theorem eval_subst (e : Expr) (s : Nat → Expr) (env : Nat → Int) :
    (e.subst s).eval env = e.eval (fun i => (s i).eval env) :=
  Checked.eval_subst e s env

-- Under the Var constructor, slots 0, 1 and 2 hold env, s and i.
def left : Raw := .app (.app (.const "Expr.eval") (.app (.var 1) (.var 2))) (.var 0)
def mapped : Raw := .lam (.con "Nat")
  (.app (.app (.const "Expr.eval") (.app (.var 2) (.var 0))) (.var 1))
def right : Raw := .app mapped (.var 2)

theorem assigned :
    bridge.claim.target = equality (.con "Int") left right ∧
    Refine.work Standard.profile.env bridge =
      .ok (.fixed bridge (Beta.derivation (.con "Int") left right 4096)) := by
  with_unfolding_all exact ⟨rfl, rfl⟩

run_meta Svr.audit [``assigned, ``eval_subst, ``Checked.eval_subst.accounted,
  ``Checked.eval_subst.complete]
#print axioms assigned
#print axioms eval_subst

end EnvironmentBook
