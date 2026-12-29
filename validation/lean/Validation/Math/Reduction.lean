import Lean.Elab.Tactic.BuiltinTactic

namespace Validation.Math

open Lean in
/-- Build reflexivity on the explicit right side. The kernel checks conversion
of the reflected left side once, without a second pass through unification. -/
def byReduction : Elab.Tactic.TacticM Unit := do
  let goal ← Elab.Tactic.getMainGoal
  let type ← goal.getType
  if let some (_, _, rhs) := type.eq? then
    goal.assign (← Meta.mkEqRefl rhs)
  else if let some (_, rhs) := type.iff? then
    goal.assign (mkApp (mkConst ``Iff.refl) rhs)
  else
    throwError "expected an equality or equivalence"

end Validation.Math
