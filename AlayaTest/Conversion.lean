import Alaya.Proof.Conversion
import Alaya.Language.Audit

namespace AlayaTest.Conversion
open Alaya Alaya.Proof

-- The kernel must be able to inspect parameters even under a type
-- constructor in a binder. Testing just the compiled comparison misses this.
private def term (n : Nat) : Raw :=
  .lam (.arr (.con "List" [.param n]) .prop) (.const "f" [.con "List" [.param n]])

example : (term 3 == term 3) = true := by decide +kernel
example : (term 3 == term 4) = false := by decide +kernel

example (x y : Raw) : (x == y) = true ↔ x = y := beq_iff_eq

run_meta Alaya.Language.audit [
  ``AtStep.normal_faithful, ``AtStep.beta_sound, ``AtStep.convert_iff, ``AtStep.convert_sound]

end AlayaTest.Conversion
