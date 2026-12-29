import Validation.Math.Arithmetic
import AlayaTest.Support

open Alaya Alaya.Prelude Validation.Math

namespace AlayaTest.Reflection

example : closed I evenTerm ≠ byThree := by
  fail_if_success have bad : closed I evenTerm = byThree := rfl
  exact reject_three

example : ¬ (closed I addZeroTerm ↔ ∀ n : Nat, n + 1 = n) := reject_add_one

example : outer 7 9 = 7 := rfl
example : inner 7 9 = 9 := rfl
example : outer ≠ inner := reject_swap

#guard (addZeroFact.matches Inputs.addZero)
#guard (validTrue.matches (.const "True"))
#guard !(validTrue.matches Inputs.addZero)
#guard !(addZeroFact.matches (quote% (∀ x : Nat, x + 1 = x)))
example : (quote% (∀ x : Nat, x + 0 = x)) = Inputs.addZero := rfl

end AlayaTest.Reflection
