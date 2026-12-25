import Alaya.Examples.Arithmetic
open Alaya Alaya.Prelude Alaya.Examples

namespace AlayaTest.Reflection

example : closed I evenTerm ≠ byThree := by
  fail_if_success have bad : closed I evenTerm = byThree := rfl
  exact reject_three

example : ¬ (closed I addZeroTerm ↔ ∀ n : Nat, n + 1 = n) := reject_add_one

example : outer 7 9 = 7 := rfl
example : inner 7 9 = 9 := rfl
example : outer ≠ inner := reject_swap

def validTrue : Fact I where
  id := "True.intro"
  params := 0
  statement := readTerm sig 0 [] (.const "True") .prop rfl
  proof _ := True.intro

#guard (addZeroFact.replay Inputs.addZero).toOption.isSome
#guard (validTrue.replay (.const "True")).toOption.isSome
#guard !(validTrue.replay Inputs.addZero).toOption.isSome
#guard !(addZeroFact.replay (reify% (∀ x : Nat, x + 1 = x))).toOption.isSome
example : (reify% (∀ x : Nat, x + 0 = x)) = Inputs.addZero := rfl

end AlayaTest.Reflection
