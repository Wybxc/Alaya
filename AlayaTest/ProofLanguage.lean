import Alaya.Examples.ProofExecution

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

-- A possible successful run does not suffice. Opening an existential is
-- required to work for every permitted witness, including false.
private def anyBool : Block Bool := .choose (fun _ : Bool => True) .ret

example : Run anyBool (.returned true) := .choose trivial (.ret true)
example : ¬ obligations anyBool False (· = true) := by
  intro h
  exact Bool.false_ne_true (safe_of_obligations h _ (.choose trivial (.ret false)))

-- Failure is observable even when no witness exists. The universal
-- quantification over successful runs alone would be vacuous.
example : Run (.choose (fun _ : Nat => False) .ret) .failed :=
  .empty fun ⟨_, h⟩ => h
example (K : Prop) (R : Nat → Prop) :
    ¬ Safe (.choose (fun _ : Nat => False) .ret) K R :=
  fun h => h _ (.empty fun ⟨_, hf⟩ => hf)

example : Safe (.seq (.ret 5) (.haveFact False)) False (· = (5 : Nat)) :=
  safe_of_obligations rfl

example (s : Block Nat) (K : Prop) (R : Nat → Prop) (pre : Prop)
    (ok : pre → Safe s K R) : pre → obligations s K R :=
  (weakest s K R pre).mp ok

end AlayaTest.ProofLanguage
