import Transforms.Replay.Checker
import Transforms.Runtime.Correct

namespace Transforms.Replay
open Alaya Alaya.Proof

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def polynomial : Claim := by_elab return Lean.toExpr polynomialGoal

/-- An independent statement of the arithmetic problem, with neither an
expression datatype nor the implementation in the conclusion. -/
def goal : Prop := ∀ ρ : Nat → Int,
  ((ρ 0 + 0) * ((ρ 1 + 0) + 0) + ((ρ 2 + (0 + 0)) * (-3 + 0) + 0)) + 0 =
    ρ 0 * ρ 1 + ρ 2 * (-3)

theorem correspondence : polynomial.holds Collections.lib ↔ goal :=
  ⟨fun h => h Fin.elim0, fun h _ => h⟩

run_meta do
  let .ok data := Lean.Json.parse (include_str "polynomial.run.json")
    | throwError "invalid run data"
  let name := `Transforms.Replay.viaRun
  let .ok ready ← validateRun polynomial data name
    | throwError "failed to prove the fixed arithmetic identity via execution"
  let some (.thmInfo t) := ready.toKernelEnv.find? name | throwError "expected theorem"
  unless t.value.getUsedConstants.contains ``Runtime.correct do
    throwError "implementation theorem missing from the actual proof"
  Lean.setEnv ready

run_meta do
  let .ok data := Lean.Json.parse (include_str "polynomial.rewrite.json")
    | throwError "invalid rewrite data"
  let .ok (ready, deps) ← validateRequest .rewrite polynomial data `Transforms.Replay.viaRewrite
    | throwError "rewrite proof failed"
  unless deps == ["Int.add_zero"] do throwError "unexpected rewrite dependency"
  Lean.setEnv ready

theorem polynomial_by_execution : goal := correspondence.mp viaRun
theorem polynomial_by_rewrite : goal := correspondence.mp viaRewrite

/- Regression at the proof term boundary, deliberately bypassing the
executable diagnostics. Zero plus x is equivalent to x but was not returned. -/
run_meta do
  let single := singleGoal
  let x : Tree := .var 0
  let start : Tree := .add x (.const 0)
  let .ok _ ← kernelRun single ⟨ruleID, start, x, 2⟩ `Transforms.Replay.PositiveControl
    | throwError "kernel positive control failed"
  for r in [Receipt.mk ruleID start (.const 0) 2,
            Receipt.mk ruleID start (.add (.const 0) x) 2,
            Receipt.mk ruleID start x 1] do
    let .error err ← kernelRun single r `Transforms.Replay.Bad | throwError "forged execution reached kernel"
    unless err.phase == "kernel" do throwError "wrong rejection phase"
  let .error err ← kernelRun {single with target := .const "True"}
    ⟨ruleID, start, x, 2⟩ `Transforms.Replay.BadTarget | throwError "accepted unrelated goal"
  unless err.phase == "kernel" do throwError "wrong target rejection phase"

run_meta Alaya.Language.audit [``correspondence, ``viaRun, ``viaRewrite,
  ``polynomial_by_execution, ``polynomial_by_rewrite]
#print axioms Transforms.Replay.polynomial_by_execution

end Transforms.Replay
