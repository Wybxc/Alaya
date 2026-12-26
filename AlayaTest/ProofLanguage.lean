import Alaya.Examples.ProofLanguage

namespace AlayaTest.ProofLanguage

open Alaya.Examples Block

-- Truth of the external claim does not imply all the assertions were proved.
example : True ∧ ¬ obligations (.haveFact False : Block Unit) True (fun _ => True) :=
  ⟨trivial, fun h => h.1⟩

-- A return exits the proof. A statement following that exit is unreachable.
example : obligations (.seq (.ret 5) (.haveFact False) : Block Nat) False (· = 5) := rfl
example : ¬ obligations (.skip : Block Nat) False (· = 5) := id

private def upperBound (x y : Nat) : Block Nat :=
  .split (y ≤ x) (Decidable.em _) (.ret x) (.ret y)

example (x y : Nat) : ∃ z, x ≤ z ∧ y ≤ z := by
  apply returns (upperBound x y)
  exact ⟨fun h => ⟨Nat.le_refl _, h⟩, fun h => ⟨Nat.le_of_not_ge h, Nat.le_refl _⟩⟩

-- The chosen witness is used locally. The external postcondition is independent.
example (p : Nat → Prop) (h : ∃ n, p n) : ∃ n, p n :=
  returns (.choose p (fun n => .ret n)) ⟨h, fun _ => id⟩

example (P Q R : Prop) (p : P) (f : P → Q) (g : Q → R) : R :=
  establishes (.seq (.call P Q f) (.call Q R g)) ⟨p, fun hq => ⟨hq, id⟩⟩

-- Coverage is stronger than the validity of the root. A required child
-- cannot be omitted even if the reconstruction ignores its result.
private def mandatory : Plan (fun b : Bool => b = true) true :=
  .refine (fun _ : Unit => false) (fun _ => rfl) (fun _ => .need false)

example : ¬ mandatory.Covered := fun h => Bool.false_ne_true (h ())

end AlayaTest.ProofLanguage
