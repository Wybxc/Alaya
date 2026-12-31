import Svr.Verification.Generate
import Svr.Verification.Inline
import Svr.Protocol
import Svr.Verification.Evidence
import Svr.Link.Resolve
import Svr.Link.Recursive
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

private def clauses (bindings : Clause.Bindings) (cs : List Clause) :
    MetaM (Lean.Expr × Svr.Spec.Declaration) := do
  let mut plain := []
  let mut view := none
  for c in cs.reverse do
    match c with
    | .spatial p => view := some (match view with | none => p | some q => .sep p q)
    | _ => plain := c :: plain
  if let some p := view then
    if let .error err := p.check then throwError "{err}"
  return (← Clause.conjunction bindings plain,view)

/-- The typed ABI freezes every shared field, including for `fn` slots
and separately compiled declarations. The proof must still establish
these equalities on every return. They never depend on a host hint. -/
def postconditions (sg : Svr.Rust.Signature) (post : List Clause) : List Clause :=
  sg.frozen.foldr (fun (input,offset) clauses =>
    let out := sg.inputs.length + sg.resultWidth + offset
    let eq := Clause.scalar (.bin .eq (.slot out) (.slot input))
    eq :: clauses) post

/-- Providers and separately compiled clients have the same contract
interpreter. The kernel checks that each footprint fits the public ABI. -/
def specification (bindings : Clause.Bindings) (sg : Svr.Rust.Signature) (pre post : List Clause)
    (mode : Correctness) :
    MetaM Lean.Expr := do
  let (requires,before) ← clauses bindings pre
  let (ensures,after) ← clauses bindings (postconditions sg post)
  let spec := mkApp4 (mkConst ``PublicSpec.clauses) (toExpr sg) requires ensures (toExpr mode)
  if before.isNone && after.isNone then return spec
  unless Svr.Spec.Declaration.Fits sg.ownedTypes sg.tail before do
    throwError "spatial preconditions must select distinct, nonempty borrowed fields"
  unless Svr.Spec.Declaration.Fits sg.ownedTypes (finalSlots sg) after do
    throwError "spatial postconditions must select distinct, nonempty returned owner fields"
  let complete := mkApp3 (mkConst ``PublicSpec.withViews) spec (toExpr before) (toExpr after)
  let .forallE _ legal .. ← Meta.inferType complete | throwError "invalid footprint proof type"
  return mkApp complete (← Meta.mkDecideProof legal)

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
    simp [$[$defs:ident],*, condition, focus, VC.premises, Svr.Spec.Formula.holds, actionVC, requireThen, Svr.VC.first, casesVC, resumeVC,
      Alaya.Logic.implies, le_iff, lt_iff, PublicSpec.contract, PublicSpec.clauses, PublicSpec.withViews,
      allowedResult, Svr.Link.Recursive.below,
      exactFields, Arithmetic.op, Scalar.eval, Op.apply, fits, bit, resumed, get_patch,
      get_snapshot, get_gather, read_drop, read_take, read_list, data_list,
      cycleCondition, decreases, Correctness.covers, Svr.VC.Invariant.facts, LoopHint.invariant, LoopHint.bounded, LoopHint.stable, LoopHint.holds, LoopHint.reached, LoopHint.variant,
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
