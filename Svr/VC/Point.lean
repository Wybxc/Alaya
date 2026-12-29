import Svr.VC.Replay
import Svr.Logic.WP

/-! Proof scripts and local claims are data for checking, outside the
machine. A marker sees only initialized places visible at this point. -/
namespace Svr.VC
open Svr.Rust Svr.Semantics Svr.Logic Lean

inductive Request where
  | auto
  | hole
  | exact (fact : Operand)
  | rule (name : String) (args : List Operand) (premises : List (Option Operand))
  deriving Lean.ToExpr

structure Script where
  point : Point
  steps : List (Option Operand × Request)
  deriving Lean.ToExpr

inductive Method where
  | auto
  | hole
  | exact (fact : Scalar)
  | rule (name : String) (args : List Scalar) (premises : List (Option Scalar))
  deriving ToExpr

@[irreducible] def Goal (_ : Point) (_ : Method) (_ : Store) (p : Prop) : Prop := p

/-- Keep the author's local claim intact until its evidence has been
matched. In particular simplification must not erase both sides of a
reflexive comparison before applying the requested rule. -/
@[irreducible] def Assertion (s : Store) (test : Scalar) : Prop := test.eval s = 1

abbrev Steps := List (Method × Option Scalar)

private def read (b : Body) (f : Frame) (refs : Refs) (visible : List Place) (op : Operand) :
    Except String Scalar := do
  let (expr, events) ← (operand b refs op).run []
  let _ ← replayEvents b.slots.length f events
  for e in events do
    if let .access _ p .. := e then
      unless visible.contains p do throw "moved or out-of-scope place in proof!"
  return expr

def mark (scripts : List Script) (b : Body) (f : Frame) (pc : Point) : Action → Except String Steps
  | .marker i visible e => do
    let some script := scripts[i]? | throw "missing proof script"
    unless script.point == pc do throw "proof at the wrong program point"
    let load := read b f e.target.refs visible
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
  | _ => pure []

/-- The local claim is protected from simplification until the Alaya
rule has been selected. Its proof can then be used in the suffix. -/
def focus (pc : Point) (s : Store) (rest : Prop) : Steps → Prop
  | [] => rest
  | (how, none) :: more => Goal pc how s (focus pc s rest more)
  | (how, some cut) :: more =>
    Goal pc how s (Assertion s cut) ∧ (cut.eval s = 1 → focus pc s rest more)

theorem focus_next {pc : Point} {s : Store} {rest : Prop} {steps : Steps}
    (checked : focus pc s rest steps) : rest := by
  induction steps with
  | nil => exact checked
  | cons step _ ih =>
    rcases step with ⟨how,_|cut⟩
    · apply ih; simpa only [focus, Goal] using checked
    · simp only [focus, Goal, Assertion] at checked
      exact ih (checked.2 checked.1)

end Svr.VC
