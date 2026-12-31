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

structure Application where
  owner : String
  law : String
  args : List Svr.Spec.SpatialFormula
  deriving ToExpr

/-- The comparison proved in the ordinary mathematical language.
This conversion is justified by the scalar semantics for the same snapshot. -/
def relation (s : Values) : Scalar → Prop
  | .bin .le a b => a.eval s ≤ b.eval s
  | .bin .lt a b => a.eval s < b.eval s
  | .bin .eq a b => a.eval s = b.eval s
  | other => other.eval s = 1

theorem relation_iff (s : Values) (p : Scalar) : relation s p ↔ p.eval s = 1 := by
  cases p with
  | bin op a b => cases op <;> simp [relation, Scalar.eval, Op.apply, bit]
  | _ => rfl

def given (s : Values) (goal : Scalar) : List Scalar → Prop
  | [] => relation s goal
  | p :: ps => relation s p → given s goal ps

def premises (s : Values) : List Scalar → Prop
  | [] => True
  | p :: ps => p.eval s = 1 ∧ premises s ps

theorem applyGiven {s : Values} {goal : Scalar} {ps : List Scalar}
    (proof : given s goal ps) (facts : premises s ps) : goal.eval s = 1 := by
  induction ps with
  | nil => exact (relation_iff s goal).mp proof
  | cons p ps ih => exact ih (proof ((relation_iff s p).mpr facts.1)) facts.2

inductive Step where
  | proved (goal : Scalar) (usingFacts : List Scalar) (owner law : String) (args : List Scalar)
  | math (how : Method) (cut : Option Scalar)
  | checkpoint (claim : Spec.Use Nat Scalar) (rules : List Spec.Member)
  | spatial (view : Spatial.Checkpoint)
  | via (input : Spatial.Checkpoint) (goal : Svr.Spec.SpatialFormula) (rule : Application)
  deriving ToExpr

abbrev Steps := List Step

/-- Well-formed markers alone grant no permission to apply a lemma. The
row certificate must carry the particular instantiated entailment. -/
def Derivable : Steps → Prop
  | [] => True
  | .proved p hs .. :: more => (∀ s, given s p hs) ∧ Derivable more
  | .via p q _ :: more => Spatial.Checkpoint.Entails p.formula q ∧ Derivable more
  | _ :: more => Derivable more

structure Marks where
  steps : Steps := []
  header : Option Spatial.Checkpoint := none
  rank : Option Scalar := none
  predicate : Option (Spec.PredicateSite Nat Scalar) := none
  deriving ToExpr

def Step.Fits (b : Body) (c : Control) : Step → Prop
  | .math .. | .proved .. | .checkpoint .. => True
  | .spatial p => p.Fits b c
  | .via p q _ => p.Fits b c ∧ q.balanced = true ∧ p.formula.keys.Perm q.keys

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

private def read (b : Body) (f : LifetimeLogic.Permissions) (c : Control) (visible : Place → Bool) (op : Svr.Spec.ProofTerm) :
    Except String Scalar := do
  let (expr, state) ← (readExpr id b c.refs op).run {storage := c.storage}
  let _ ← replayEvents f (requests [] state.events)
  unless (places op).all visible do throw "moved or out-of-scope place in proof!"
  return expr

/-- A proof block may prepare only the terminator of its own block.
No edge is followed. Scalar arguments may be copied into fresh call
temporaries. Writes to a pre-existing binding cannot intervene. -/
private def checkCall (b : Body) (script : Svr.Spec.ProofSite) (call : Svr.Spec.CallProof)
    (load : Svr.Spec.ProofTerm → Except String Scalar) : Except String Unit := do
  let some block := b.cfg.blocks[script.point.block]? | throw "missing call block"
  let .call slot args .. := block.terminator | throw "apply_spec requires a call in the same block"
  unless slot == call.slot do throw "apply_spec selected a different callee"
  let locals := call.places.map Place.local
  let mut fresh := []
  for s in block.statements.drop (script.point.statement + 1) do
    let safe := match s with
      | .nop | .assign _ [.unit] => true
      | .live i | .dead i | .borrow i _ => !locals.contains i
      | .assign dest _ => dest.projection.isEmpty && fresh.contains dest.local &&
        args.any fun
          | .value (.read p) => p.place == dest
          | _ => false
      | _ => false
    unless safe do throw "apply_spec crosses an intervening statement"
    match s with
    | .live j => fresh := j :: fresh
    | .dead j => fresh := fresh.erase j
    | .assign dest _ => fresh := fresh.erase dest.local
    | _ => pure ()
  for p in call.places do
    let _ ← load (.read p)

def isHeader (script : Svr.Spec.ProofSite) : Bool :=
  script.predicate.any (·.header) || script.steps.any fun
    | (_, .invariant _) | (_, .decreases _) => true
    | _ => false

private def projectSlice (b : Body) (f : LifetimeLogic.Permissions) (c : Control)
    (visible : Place → Bool) (p : Place) : Except String (Nat × Nat) := do
  unless p.projection.isEmpty && visible p do
    throw "expected a visible mutable slice"
  let (region,state) ← (Semantics.slice b c.registers p.local (.num 0)).run {storage := c.storage}
  let _ ← replayEvents f (requests [] state.events)
  let .slot i := region.length | throw "invalid slice length"
  let .fixed (.slice slot) := region.slot | throw "expected a slice base"
  return (slot,i)

/-- Contracts at the definition and declarations in client interfaces
use identical rules for projecting cells, lengths and scalar values. -/
def observePredicate (b : Body) (f : LifetimeLogic.Permissions) (c : Control)
    (visible : Place → Bool) (spec : Spec.PredicateSite Place Spec.ProofTerm) :
    Except String (Spec.PredicateSite Nat Scalar) := do
  spec.resolve (projectSlice b f c visible) (read b f c visible) b.cfg.signature.resultWidth

def publicPredicate (sg : Svr.Rust.Signature) (claim : Spec.PredicateClaim Place Spec.ProofTerm) :
    Except String (Spec.PredicateSite Nat Scalar) :=
  let b : Body := ⟨⟨sg,[],[]⟩,[]⟩
  observePredicate b (roots b) b.entry (fun p => p.local > 0 && p.local ≤ sg.parameters.length)
    ⟨claim,[]⟩

def mark (scripts : List Svr.Spec.ProofSite) (b : Body) (f : LifetimeLogic.Permissions)
    (c : Control) : Except String Marks := do
  let some .marker := b.cfg.statementAt c.pc | return {}
  let some script := scripts.find? (·.point == c.pc) | throw "missing proof script"
  let load := read b f c script.visible.contains
  let predicate ← script.predicate.mapM (observePredicate b f c script.visible.contains)
  if let some spec := predicate then
    if !spec.header then
      unless script.call.isNone && script.steps.isEmpty do throw "ambiguous proof marker"
      return {predicate}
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
    if let some ⟨.invariant _ _ (some _),_⟩ := predicate then
      if rank.isSome then throw "duplicate decreases measure"
    let some p := inv | return {rank,predicate}
    p.check
    let view : Spatial.Checkpoint := ⟨p⟩
    return {steps := [.spatial view],header := some view,rank,predicate}
  if let some call := script.call then checkCall b script call load
  let mut prior : List Scalar := []
  let mut steps := []
  for (goal, method) in script.steps do
    let cut ← goal.mapM load
    let how : Method ← match method with
      | .invariant _ | .decreases _ => throw "unexpected loop specification"
      | .checkpoint claim rules => do
        if cut.isSome then throw "a checkpoint cannot establish a scalar binding"
        let project := projectSlice b f c script.visible.contains
        steps := steps ++ [.checkpoint (← claim.resolve project load) rules]
        continue
      | .spatial p => do
        if cut.isSome then throw "a spatial assertion cannot establish a scalar binding"
        steps := steps ++ [Step.spatial ⟨← resolve p⟩]
        continue
      | .lemma owner law args hs => do
        let some p := cut | throw "an inline theorem must prove a local claim"
        let facts ← hs.mapM load
        unless facts.all prior.contains do throw "unknown local theorem premise"
        steps := steps ++ [Step.proved p facts owner law (← args.mapM load)]
        prior := p :: prior
        continue
      | .derive owner law args goal => do
        if cut.isSome then throw "a spatial lemma cannot establish a scalar binding"
        let args ← args.mapM resolve
        let first :: more := args.reverse | throw "expected a spatial premise"
        let input := more.foldl (fun p q => .sep q p) first
        input.check
        let target ← resolve goal
        unless input.keys.Perm target.keys do
          throw "a local entailment must return exactly its input footprint"
        steps := steps ++ [Step.via ⟨input⟩ target ⟨owner,law,args⟩]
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
  | .proved p hs .. :: more =>
    premises s hs ∧ (p.eval s = 1 → focus pc s rest more)
  | .math how none :: more => Goal pc how s (focus pc s rest more)
  | .math how (some cut) :: more =>
    Goal pc how s (Assertion s cut) ∧ (cut.eval s = 1 → focus pc s rest more)
  -- A field VC can never discharge an arbitrary predicate.
  | .checkpoint .. :: _ => False
  | .spatial p :: more =>
    p.formula.holds s ∧ (p.formula.holds s → focus pc s rest more)
  | .via p q _ :: more =>
    p.formula.holds s ∧ (q.holds s → focus pc s rest more)

theorem focus_next {reserve : Nat} {scope : Spatial.Scope} {pc : Point} {s : Values} {rest : Prop} {steps : Steps}
    {i : Image} {c : Control} {loans : Svr.Spec.Schedule} {ps : LifetimeLogic.Permissions}
    {K : Values → Prop} (ok : Supported i.body c steps)
    (rules : Derivable steps) (checked : focus pc s rest steps) (next : rest → StmtWP loans i c ps s K reserve privateFrame scope) :
    StmtWP loans i c ps s K reserve privateFrame scope := by
  induction steps with
  | nil => exact next checked
  | cons step more ih =>
    have tail : Supported i.body c more := fun a h => ok a (.tail _ h)
    cases step with
    | proved p hs _ _ _ =>
      exact ih tail rules.2 (checked.2 (applyGiven (rules.1 s) checked.1))
    | math how cut =>
      cases cut with
      | none => apply ih tail rules; simpa only [focus, Goal] using checked
      | some cut =>
        simp only [focus, Goal, Assertion] at checked
        exact ih tail rules (checked.2 checked.1)
    | checkpoint _ _ => exact False.elim checked
    | spatial p =>
      have fit : p.Fits i.body c := ok _ (.head _)
      exact p.establish fit checked.1 (p.use fit fun h => ih tail rules (checked.2 h))
    | via p q a =>
      have fit : Step.Fits i.body c (.via p q a) := ok _ (.head _)
      exact p.establish fit.1 checked.1 (p.applyRule fit.1 fit.2.1 fit.2.2 rules.1 fun h =>
        ih tail rules.2 (checked.2 h))

end Svr.VC
