/-! Names include an allocation generation. Loan frames are strictly
ordered by creation and a returned frame's value cannot be reused by a
later reborrow. Neither heap contents nor a particular scalar type are fixed. -/
namespace LifetimeLogic

structure Region where
  allocation : Nat
  generation : Nat
  deriving DecidableEq, Repr

inductive Name where
  | pair (region : Region)
  | field (region : Region) (serial : Nat)
  deriving DecidableEq, Repr

inductive Frames where
  | primary
  | nested (serial : Nat) (parent : Frames)
  deriving DecidableEq, Repr

def Frames.top : Frames → Nat
  | .primary => 0
  | .nested n _ => n

inductive Phase (Place : Type) where
  | parent
  | field (i : Place) (stack : Frames)
  | sealed
  deriving DecidableEq, Repr

variable {V : Type}

def record (old : Nat → Option V) (n : Nat) (z : V) :=
  fun m => if m = n then some z else old m

/-- Every live frame is unresolved and bears a fresh name above its parent. -/
def Frames.Open (done : Nat → Option V) (bound : Nat) : Frames → Prop
  | .primary => 0 < bound ∧ done 0 = none
  | .nested n parent => n < bound ∧ done n = none ∧ parent.Open done n

namespace Frames.Open
variable {done : Nat → Option V} {f : Frames} {b c : Nat}

theorem weaken (h : f.Open done b) (le : b ≤ c) : f.Open done c := by
  cases f <;> exact ⟨Nat.lt_of_lt_of_le h.1 le, h.2⟩

theorem below (h : f.Open done b) : f.top < b := by
  cases f <;> exact h.1

theorem pending (h : f.Open done b) : done f.top = none := by
  cases f with
  | primary => exact h.2
  | nested => exact h.2.1

theorem primary_pending (h : f.Open done b) : done 0 = none := by
  induction f generalizing b with
  | primary => exact h.2
  | nested _ _ ih => exact ih h.2.2

theorem fresh_record (h : f.Open done b) (le : b ≤ c) (z : V) :
    f.Open (record done c z) b := by
  induction f generalizing b with
  | primary =>
    have pos := h.1
    exact ⟨pos, by rw [record, ite_eq_right (by omega)]; exact h.2⟩
  | nested n parent ih =>
    have lt := h.1
    exact ⟨lt, by rw [record, ite_eq_right (by omega)]; exact h.2.1, ih h.2.2 (by omega)⟩

end Frames.Open

def Fresh (done : Nat → Option V) (bound : Nat) : Prop := ∀ n, bound ≤ n → done n = none

inductive Above (base : Frames) : Frames → Prop where
  | here : Above base base
  | push {f} (n : Nat) (h : Above base f) : Above base (.nested n f)

namespace Above
variable {base f : Frames}

theorem le {done : Nat → Option V} {b} (h : Above base f) (openFrames : f.Open done b) :
    base.top ≤ f.top := by
  induction h generalizing b with
  | here => exact Nat.le_refl _
  | @push f n _ ih =>
    have lower : f.Open done n := openFrames.2.2
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih lower) lower.below)

theorem top_unique {done : Nat → Option V} {b} (h : Above base f) (openFrames : f.Open done b)
    (eq : base.top = f.top) : base = f := by
  cases h with
  | here => rfl
  | @push f n prior =>
    have lower : f.Open done n := openFrames.2.2
    exact False.elim ((Nat.ne_of_lt (Nat.lt_of_le_of_lt (prior.le lower) lower.below)) eq)

end Above
end LifetimeLogic
