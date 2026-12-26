import Svr.Proof.BetaHistory
import Svr.Proof.Review

/-! The change of environment in the variable case of substitution.
Inspect the actual obligation and require the exact two instructions.
The whole proof is independently installed with search disabled. -/
namespace EnvironmentBook
open Alaya Alaya.Proof Alaya.Examples.Expressions Svr.Proofs
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

def input : Input := {basis := Standard.profile}

run_meta do
  let text := include_str "proofs/induction/environment.json"
  let [p] := (← readBook text).programs | throwError "expected one proof"
  let .ok tree := plan input p | throwError "invalid proof"
  unless tree.jobs.size == 18 do throwError "wrong number of obligations"
  let some job := tree.jobs[5]? | throwError "missing variable equation"
  let _ ← explicitBook input text `EnvironmentBook.Checked
  Lean.addDecl (.defnDecl {
    name := `EnvironmentBook.program, type := Lean.toTypeExpr Program,
    value := Lean.toExpr p, levelParams := [], hints := .abbrev, safety := .safe})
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

-- Reuse the installed schedule equation. Re-evaluating the entire
-- planner at this projection is unnecessary.
private theorem position {s : TypeSig} {m : TypeInterp s} {lib : Library m}
    {r : Intent.Registry} {p : Program} {root : Claim} {jobs : List Obligation}
    (proof : Accounted lib r p root jobs)
    (row : jobs[5]? = some bridge) :
    ((Intent.schedule r p).toOption.bind fun items => items[5]?) =
       some (Intent.Requirement.ofJob bridge) := by
  rw [proof.2.1]
  change (jobs.map Intent.Requirement.ofJob)[5]? = _
  rw [List.getElem?_map, row]
  rfl

set_option maxHeartbeats 1300000 in
theorem assigned_source :
    ((Intent.schedule (Intent.registry input program) program).toOption.bind
      fun items => items[5]?) = some (Intent.Requirement.ofJob bridge) := by
  have atSource := position Checked.eval_subst.accounted rfl
  exact atSource

open Alaya.Proof.Acceptance in
theorem reviewed {s : Session} {w w' : World} {out : Lean.Name} {tree : Plan}
    {action : Lean.MetaM (Rule × List Answer)} {result}
    (ready : review input program none out = .ok (tree, action))
    (ok : Runs s action w result w') :
    Beta.Judgment input.basis.env bridge.claim (.con "Int") left right := by
  have checked := Review.requirement ready ok (job := bridge) (k := 5) rfl assigned_source
  obtain ⟨_, _, _, _, validated⟩ := checked.validate assigned.2
  exact Beta.validated validated

run_meta Svr.audit [``assigned_source, ``reviewed, ``assigned, ``eval_subst, ``Checked.eval_subst.accounted,
  ``Checked.eval_subst.complete]
#print axioms assigned_source
#print axioms reviewed
#print axioms assigned
#print axioms eval_subst

end EnvironmentBook
