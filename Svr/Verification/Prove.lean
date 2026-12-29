import Svr.Verification.Generate
import Svr.Verification.Inline
import Svr.Verification.Resolve
import Svr.VC.Infer

namespace Svr.Verification
open Lean Lean.Elab Alaya
open Svr.Rust Svr.Semantics Svr.Logic Svr.Spec Svr.VC

def Assisted (api : PublicSpec) (need : Demand) (facts : Store → Prop) : Prop :=
  ∀ s, facts s → api.contract.pre s → need s (api.contract.post s)

theorem close (api : PublicSpec) (need : Demand) (facts : Store → Prop)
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
  return mkApp3 (mkConst ``PublicSpec.clauses) (toExpr f.cfg.layout)
    (← Clause.conjunction bindings f.requires) (← Clause.conjunction bindings post)

/-- The solver receives only the public interface, input facts and the
shared demands. Proof language names are resolved against the chosen basis. -/
def prove (basis : Language.Basis) (imports : Imports) (f : Input.Procedure) (api : Lean.Expr)
    (g : Generated) : Term.TermElabM Lean.Expr := do
  let (ids, names) ← rulesFor basis f.proofs
  let defs := g.equations.map mkIdent
  let term ← `(by
    unfold Assisted
    intro s facts h
    simp [$[$defs:ident],*, demand, focus, actionWP, requireThen, Svr.VC.first, casesWP, resumeWP,
      Alaya.Logic.implies, le_iff, lt_iff, PublicSpec.contract, PublicSpec.clauses,
      Scalar.eval, Op.apply, fits, bit, publish,
      update, values, Contract.call, wp_establish, wp_return] at facts h ⊢
    <;> (repeat' first | apply And.intro | intro) <;> svr_discharge [$ids:str,*] [$names:ident,*])
  let (facts, evidence) ← factsFor imports f.uses
  let solution ← solve term (mkApp3 (mkConst ``Assisted) api g.root.need facts)
  checkHoles f.proofs
  return mkApp5 (mkConst ``close) api g.root.need facts evidence solution

end Svr.Verification
