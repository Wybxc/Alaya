import Alaya.Proof.Goal
import Alaya.Semantics.Denotation

/-! Successful replay produces evidence indexed by the exact requested goal. -/

namespace Alaya

variable {s : Signature} {I : Interpretation s}

set_option genSizeOf false in
/-- An independently checked proposition, its erasure equation and a Lean proof. -/
structure Evidence (I : Interpretation s) (goal : Raw) where
  statement : Term s 0 [] .prop
  faithful : statement.erase = goal
  proof : closed I statement

inductive Solved (I : Interpretation s) : Goal → Type where
  | atom : Evidence I t → Solved I (.atom t)
  | both : Solved I l → Solved I r → Solved I (.both l r)

end Alaya
