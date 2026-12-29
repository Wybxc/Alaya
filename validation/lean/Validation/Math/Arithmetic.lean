import Validation.Math.Inputs
import Alaya.Module.Fact
import Alaya.Reflection

namespace Validation.Math
open Alaya
open Prelude

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def evenTerm := readTerm sig 0 [] Inputs.even (nat ⇒ᵀ .prop)
def even : Nat → Prop := unquote% Inputs.even

theorem even_correspondence : closed I evenTerm = even := rfl

/-- The original input and the emitted predicate share a checked meaning. -/
def checkedEven : ClosedCorrespondence I Inputs.even (nat ⇒ᵀ .prop) even :=
  Correspondence.ofCheck rfl even_correspondence

theorem even_spec (n : Nat) : even n ↔ ∃ k : Nat, n = 2 * k := Iff.rfl

theorem double_even (n : Nat) : even (2 * n) := ⟨n, rfl⟩

def reified : Raw := quote% (fun n : Nat => ∃ k : Nat, n = 2 * k)
theorem reified_exact : reified = Inputs.even := rfl

def reflectedGoal : Raw := quote% (∀ n : Nat, ∃ k : Nat, 2 * n = 2 * k)
theorem goal_exact : reflectedGoal = Inputs.evenGoal := rfl

def checkedGoal := readTerm sig 0 [] reflectedGoal .prop
theorem goal_correspondence : closed I checkedGoal ↔ ∀ n : Nat, even (2 * n) := Iff.rfl
theorem reflected_goal : closed I checkedGoal := goal_correspondence.mpr double_even

def addZeroTerm := readTerm sig 0 [] Inputs.addZero .prop
def addZeroNative : Prop := unquote% Inputs.addZero
theorem addZero_correspondence : closed I addZeroTerm ↔ addZeroNative := Iff.rfl
def addZeroFact : Fact I where
  id := "Nat.add_zero"
  params := 0
  statement := addZeroTerm
  proof _ := Nat.add_zero

def byThree (n : Nat) : Prop := ∃ k : Nat, n = 3 * k

theorem two_not_three : even 2 ∧ ¬ byThree 2 := by
  constructor
  · exact ⟨1, rfl⟩
  · rintro ⟨k, hk⟩
    omega

theorem reject_three : closed I evenTerm ≠ byThree := by
  rw [even_correspondence]
  intro h
  exact two_not_three.2 (Eq.mp (congrFun h 2) two_not_three.1)

theorem reject_add_one : ¬ (closed I addZeroTerm ↔ ∀ n : Nat, n + 1 = n) := by
  intro h
  have bad := h.mp (show closed I addZeroTerm from Nat.add_zero) 0
  contradiction

def outer : Nat → Nat → Nat := unquote% Inputs.nested
def inner : Nat → Nat → Nat := unquote% Inputs.swapped
theorem reject_swap : outer ≠ inner := by
  intro h
  have bad : (7 : Nat) = 9 := congrFun (congrFun h 7) 9
  contradiction

end Validation.Math
