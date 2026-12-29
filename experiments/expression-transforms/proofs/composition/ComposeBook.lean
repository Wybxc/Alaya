import Transforms.Compose.Replay
import TransformProof
import Transforms.Runtime.Correct

namespace Transforms.Compose
open Alaya Alaya.Proof
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def frozen : Claim := by_elab return Lean.toExpr copyGoal

theorem exact_request : frozen = copyGoal := by
  with_unfolding_all rfl

def receipt : Receipt := by_elab
  let .ok r := (Lean.Json.parse (include_str "copy.compose.json")).bind decode
    | throwError "invalid composition evidence"
  return Lean.toExpr r

run_meta do
  let _ ← install copyGoal receipt `Transforms.Compose.checked

def original : Prop :=
  ∀ ρ : Nat → Int,
    (let z := ρ 0 + 0
     (z * (ρ 1 + 0) + (z + 0)) + 0) = ρ 0 * ρ 1 + ρ 0

theorem correspondence : frozen.holds Collections.lib ↔ original :=
  ⟨fun h => h Fin.elim0, fun h _ => h⟩

theorem inline_and_simplify : original := correspondence.mp checked.conclusion

/-- The input is propositionally and definitionally equivalent. It still
has different syntax and must not pass as this particular request. -/
def betaGoal : Claim :=
  {frozen with target := .app (.lam .prop (.var 0)) frozen.target}

theorem beta_equivalent : betaGoal.holds Collections.lib := checked.conclusion

def padded (r : Receipt) : Receipt :=
  {r with intermediate := .add r.intermediate (.const 0), secondDepth := r.secondDepth + 1}

/-- A genuine simplification of the padded intermediate reaches the
right output. The first call never returned this intermediate. -/
theorem alternative_simplifies : (padded receipt).second = .ok receipt.output := rfl

run_meta do
  let r := receipt
  for (g, e) in [(betaGoal, r), ({copyGoal with allowed := [subID]}, r),
      (copyGoal, padded r), (copyGoal, {r with firstDepth := r.firstDepth - 1}),
      (copyGoal, {r with secondDepth := r.secondDepth - 1})] do
    let .error reason ← kernel g e `Transforms.Compose.Invalid
      | throwError "invalid execution or substituted request reached the kernel"
    unless reason.startsWith "kernel:" do throwError "{reason}"

run_meta Alaya.Language.audit [``exact_request, ``checked, ``correspondence, ``inline_and_simplify, ``beta_equivalent,
  ``alternative_simplifies]
#print axioms inline_and_simplify

end Transforms.Compose
