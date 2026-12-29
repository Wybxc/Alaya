import Svr.Verification.Generate
import Svr.Verification.Inline
import Svr.Protocol
import Svr.Verification.Evidence
import Svr.Link.Resolve
import Svr.VC.Infer

namespace Svr.Verification
open Svr.Protocol
open Lean Lean.Elab Alaya
open Svr.Rust Svr.Semantics Svr.Logic Svr.Spec Svr.VC

def Assisted (api : PublicSpec) (need : Condition) (facts : Values → Prop) : Prop :=
  ∀ s, facts s → api.contract.pre s → need (gather s api.signature.order) (api.contract.post s)

theorem close (api : PublicSpec) (need : Condition) (facts : Values → Prop)
    (evidence : ∀ s, facts s) (proof : Assisted api need facts) : Discharged api need :=
  fun s pre => proof s (evidence s) pre

private theorem le_iff (a b : Int) : Int.le a b ↔ a ≤ b := Iff.rfl
private theorem lt_iff (a b : Int) : Int.lt a b ↔ a < b := Iff.rfl

def solve (term : Term) (goal : Lean.Expr) : Term.TermElabM Lean.Expr := do
  let proof ← Term.withoutErrToSorry do
    let p ← Term.elabTermEnsuringType term goal
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars p
  if let some err := (← Core.getMessageLog).toList.find? (·.severity == .error) then
    throwError "{err.data}"
  if proof.hasMVar || proof.hasSorry then throwError "a verification condition is not proved"
  return proof

def specification (bindings : Clause.Bindings) (f : Input.Procedure) (post : List Clause) :
    MetaM Lean.Expr := do
  return mkApp3 (mkConst ``PublicSpec.clauses) (toExpr f.cfg.signature)
    (← Clause.conjunction bindings f.requires) (← Clause.conjunction bindings post)

structure Solution where
  proof : Lean.Expr
  candidate : Json := .null
  reused : Bool := false

/-- Hints can save search, never the current kernel check. A stale proof,
a malformed edge or an unapproved axiom is a miss. Restore the environment
before trying the ordinary solver. -/
private def replay (name : Name) (target : Lean.Expr) (rows : Array Name) (hint : Json) :
    Term.TermElabM (Option Lean.Expr) := do
  let .ok e := ProofData.decode (← getEnv) rows hint | return none
  let state ← saveState
  try
    let p ← proveChecked name target e
    Language.audit [name]
    return some p
  catch _ =>
    state.restore
    return none

/-- The solver receives only the public interface, input facts and the
shared side conditions. Proof language names are resolved against the chosen basis. -/
def prove (basis : Language.Basis) (imports : Imports) (f : Input.Procedure) (api : Lean.Expr)
    (g : Generated) (hint : Option Json) : Term.TermElabM Solution := do
  let (ids, names) ← rulesFor basis f.proofs
  let defs := g.equations.map mkIdent
  let term ← `(by
    unfold Assisted
    intro s facts h
    simp [$[$defs:ident],*, condition, focus, actionVC, requireThen, Svr.VC.first, casesVC, resumeVC,
      Alaya.Logic.implies, le_iff, lt_iff, PublicSpec.contract, PublicSpec.clauses, allowedResult,
      exactFields, Arithmetic.op, Scalar.eval, Op.apply, fits, bit, resumed, get_patch,
      get_snapshot, get_gather, read_drop, read_take, read_list, data_list,
      cycleCondition, LoopHint.invariant, LoopHint.bounded, LoopHint.stable, LoopHint.holds, LoopHint.reached, LoopHint.variant,
      List.range'_succ, List.idxOf_cons, values, Contract.call] at facts h ⊢
    <;> (repeat' first | apply And.intro | intro) <;> svr_discharge [$ids:str,*] [$names:ident,*])
  let (facts, evidence) ← factsFor imports f.uses
  let goal := mkApp3 (mkConst ``Assisted) api g.root.need facts
  let finish := mkApp5 (mkConst ``close) api g.root.need facts evidence
  if let some data := hint then
    if let some checked ← replay (g.root.need.constName! ++ `solution) goal g.equations data then
      return ⟨finish checked, data, true⟩
  let solution ← solve term goal
  checkHoles f.proofs
  let proposal ← if hint.isSome then do
      pure ((ProofData.encode (← getEnv) g.equations solution).toOption.getD .null)
    else pure .null
  return ⟨finish solution, proposal, false⟩

end Svr.Verification
