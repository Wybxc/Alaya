import Svr.Spec.Public

/-! Two public statements for a returned field of a homogeneous pair.
The selected index is observable on return. In particular, choosing either
maximal field when the inputs are equal satisfies the same statement. -/
namespace Svr.Spec
open Svr.Semantics Svr.Rust

inductive Selection where
  | first
  | maximum
  deriving Lean.ToExpr, DecidableEq

def Selection.accepts (s : Store) (i : Int) : Selection → Prop
  | .first => i = 0
  | .maximum => (i = 0 ∧ s 1 ≤ s 0) ∨ (i = 1 ∧ s 0 ≤ s 1)

def ReturnedView (policy : Selection) (s r : Store) : Prop :=
  r 1 = s 0 ∧ r 2 = s 1 ∧ policy.accepts s (r 0)

def pairLayout (ty : Range) (holder : Nat) : Layout :=
  ⟨[ty,ty], [⟨0,1⟩,ty,ty], [⟨holder,0,2⟩], true⟩

def selector (ty : Range) (holder : Nat) (policy : Selection) : PublicSpec :=
  ⟨pairLayout ty holder, fun _ => True, ReturnedView policy⟩

theorem ReturnedView.chosen {policy : Selection} {s r : Store} (h : ReturnedView policy s r) :
    ∃ i : Nat, i < 2 ∧ r 0 = i ∧ policy.accepts s i := by
  have choice := h.2.2
  have either : r 0 = 0 ∨ r 0 = 1 := by
    cases policy <;> simp only [Selection.accepts] at choice <;> omega
  rcases either with left | right
  · exact ⟨0, by decide, left, by simpa [left] using choice⟩
  · exact ⟨1, by decide, right, by simpa [right] using choice⟩

theorem maximal {s r : Store} (h : ReturnedView .maximum s r) :
    s (r 0).toNat = max (s 0) (s 1) := by
  rcases h.2.2 with ⟨eq, ge⟩ | ⟨eq, ge⟩
  · rw [eq, Int.max_eq_left ge]; rfl
  · rw [eq, Int.max_eq_right ge]; rfl

end Svr.Spec
