import Svr.VC.Replay
import Svr.Spec.Annotation

/-! Proof scripts and local claims are data for checking, outside the
machine. A marker sees only initialized places visible at this point. -/
namespace Svr.VC
open Svr.Rust Svr.Semantics Svr.Logic Lean

inductive Method where
  | auto
  | hole
  | exact (fact : Scalar)
  | rule (name : String) (args : List Scalar) (premises : List (Option Scalar))
  deriving ToExpr

@[irreducible] def Goal (_ : Point) (_ : Method) (_ : Values) (p : Prop) : Prop := p

/-- Keep the author's local claim intact until its evidence has been
matched. In particular simplification must not erase both sides of a
reflexive comparison before applying the requested rule. -/
@[irreducible] def Assertion (s : Values) (test : Scalar) : Prop := test.eval s = 1

abbrev Steps := List (Method × Option Scalar)

private def places : Svr.Spec.ProofTerm → List Place
  | .unit | .num _ => []
  | .read p => [p]
  | .bin _ a b => places a ++ places b

private def read (b : Body) (f : LifetimeLogic.Permissions) (c : Control) (visible : List Place) (op : Svr.Spec.ProofTerm) :
    Except String Scalar := do
  let (expr, state) ← (readExpr id b c.refs op).run {storage := c.storage}
  let _ ← replayEvents f (requests [] state.events)
  unless (places op).all visible.contains do throw "moved or out-of-scope place in proof!"
  return expr

/-- A proof block may prepare only the terminator of its own block.
No edge is followed. Only temporary storage, zero-width assignments and
reborrows for argument preparation may intervene. -/
private def checkCall (b : Body) (script : Svr.Spec.ProofSite) (call : Svr.Spec.CallProof)
    (load : Svr.Spec.ProofTerm → Except String Scalar) : Except String Unit := do
  let some block := b.cfg.blocks[script.point.block]? | throw "missing call block"
  let .call slot .. := block.terminator | throw "apply_spec requires a call in the same block"
  unless slot == call.slot do throw "apply_spec selected a different callee"
  let locals := call.places.map Place.local
  for s in block.statements.drop (script.point.statement + 1) do
    let safe := match s with
      | .nop | .assign _ [.unit] => true
      | .live i | .dead i | .borrow i _ => !locals.contains i
      | _ => false
    unless safe do throw "apply_spec crosses an intervening statement"
  for p in call.places do
    let _ ← load (.read p)

def mark (scripts : List Svr.Spec.ProofSite) (b : Body) (f : LifetimeLogic.Permissions)
    (c : Control) : Except String Steps := do
  let some .marker := b.cfg.statementAt c.pc | return []
  let some script := scripts.find? (·.point == c.pc) | throw "missing proof script"
  let load := read b f c script.visible
  if let some call := script.call then checkCall b script call load
  let mut prior : List Scalar := []
  let mut steps := []
  for (goal, method) in script.steps do
    let cut ← goal.mapM load
    let how : Method ← match method with
      | .auto => pure .auto
      | .hole => pure .hole
      | .rule name args premises => do
        let hypotheses ← premises.mapM (fun p => p.mapM load)
        unless hypotheses.all (fun f => f.all prior.contains) do throw "unknown proof premise"
        pure (.rule name (← args.mapM load) hypotheses)
      | .exact fact => do
        let claim ← load fact
        unless prior.contains claim && cut.all (· == claim) do throw "invalid local proof reference"
        pure (.exact claim)
    if let some claim := cut then prior := claim :: prior
    steps := steps ++ [(how,cut)]
  return steps

/-- The local claim is protected from simplification until the Alaya
rule has been selected. Its proof can then be used in the suffix. -/
def focus (pc : Point) (s : Values) (rest : Prop) : Steps → Prop
  | [] => rest
  | (how, none) :: more => Goal pc how s (focus pc s rest more)
  | (how, some cut) :: more =>
    Goal pc how s (Assertion s cut) ∧ (cut.eval s = 1 → focus pc s rest more)

theorem focus_next {pc : Point} {s : Values} {rest : Prop} {steps : Steps}
    (checked : focus pc s rest steps) : rest := by
  induction steps with
  | nil => exact checked
  | cons step _ ih =>
    rcases step with ⟨how,_|cut⟩
    · apply ih; simpa only [focus, Goal] using checked
    · simp only [focus, Goal, Assertion] at checked
      exact ih (checked.2 checked.1)

end Svr.VC
