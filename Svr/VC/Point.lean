import Svr.VC.Replay
import Svr.Logic.Program.Checkpoint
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

inductive Step where
  | math (how : Method) (cut : Option Scalar)
  | spatial (view : Spatial.Checkpoint)
  deriving ToExpr

abbrev Steps := List Step

structure Marks where
  steps : Steps := []
  header : Option Spatial.Checkpoint := none
  rank : Option Scalar := none
  deriving ToExpr

def Step.Fits (b : Body) (c : Control) : Step → Prop
  | .math .. => True
  | .spatial p => p.Fits b c

instance (b c a) : Decidable (Step.Fits b c a) := by
  cases a <;> unfold Step.Fits <;> infer_instance

def Supported (b : Body) (c : Control) (steps : Steps) := ∀ a ∈ steps, Step.Fits b c a

instance (b c steps) : Decidable (Supported b c steps) := by
  unfold Supported
  infer_instance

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

def isHeader (script : Svr.Spec.ProofSite) : Bool :=
  script.steps.any fun
    | (_, .invariant _) | (_, .decreases _) => true
    | _ => false

def mark (scripts : List Svr.Spec.ProofSite) (b : Body) (f : LifetimeLogic.Permissions)
    (c : Control) : Except String Marks := do
  let some .marker := b.cfg.statementAt c.pc | return {}
  let some script := scripts.find? (·.point == c.pc) | throw "missing proof script"
  let load := read b f c script.visible
  let address := fun p => do
    let .slot i ← load (.read p) | throw "expected an initialized scalar place"
    return i
  let resolve := fun (p : Svr.Spec.ProofFormula) => do
    let view ← p.resolve address load
    view.check
    return view
  if isHeader script then
    if script.call.isSome then throw "a loop specification cannot prepare a call"
    let mut rank := none
    let mut inv := none
    for step in script.steps do
      match step with
      | (none,.invariant p) =>
        let next ← resolve p
        inv := some (match inv with
          | none => next
          | some prev => .sep prev next)
      | (none,.decreases r) =>
        if rank.isSome then throw "duplicate decreases measure"
        rank := some (← load r)
      | _ => throw "a loop specification cannot contain local proof steps"
    -- Also check the assertion at any entry peeled before a stable back edge.
    let some p := inv | return {rank}
    p.check
    let view : Spatial.Checkpoint := ⟨p⟩
    return {steps := [.spatial view],header := some view,rank}
  if let some call := script.call then checkCall b script call load
  let mut prior : List Scalar := []
  let mut steps := []
  for (goal, method) in script.steps do
    let cut ← goal.mapM load
    let how : Method ← match method with
      | .invariant _ | .decreases _ => throw "unexpected loop specification"
      | .spatial p => do
        if cut.isSome then throw "a spatial assertion cannot establish a scalar binding"
        steps := steps ++ [Step.spatial ⟨← resolve p⟩]
        continue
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
    steps := steps ++ [.math how cut]
  return {steps}

/-- Mathematical cuts supply reusable facts. A spatial cut must also
return its precise field ownership before the next step runs. -/
def focus (pc : Point) (s : Values) (rest : Prop) : Steps → Prop
  | [] => rest
  | .math how none :: more => Goal pc how s (focus pc s rest more)
  | .math how (some cut) :: more =>
    Goal pc how s (Assertion s cut) ∧ (cut.eval s = 1 → focus pc s rest more)
  | .spatial p :: more =>
    p.formula.holds s ∧ (p.formula.holds s → focus pc s rest more)

theorem focus_next {pc : Point} {s : Values} {rest : Prop} {steps : Steps}
    {i : Image} {c : Control} {loans : Svr.Spec.Schedule} {ps : LifetimeLogic.Permissions}
    {K : Values → Prop} (ok : Supported i.body c steps)
    (checked : focus pc s rest steps) (next : rest → StmtWP loans i c ps s K) :
    StmtWP loans i c ps s K := by
  induction steps with
  | nil => exact next checked
  | cons step more ih =>
    have tail : Supported i.body c more := fun a h => ok a (.tail _ h)
    cases step with
    | math how cut =>
      cases cut with
      | none => apply ih tail; simpa only [focus, Goal] using checked
      | some cut =>
        simp only [focus, Goal, Assertion] at checked
        exact ih tail (checked.2 checked.1)
    | spatial p =>
      have fit : p.Fits i.body c := ok _ (.head _)
      exact p.establish fit checked.1 (p.use fit fun h => ih tail (checked.2 h))

end Svr.VC
