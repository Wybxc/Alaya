import Svr.Spec.Public

/-! A returned loan selects one cell of a nonempty homogeneous owner.
Its index is published before the final contents of the owner. The source
contract determines which of these cells the caller may receive. -/
namespace Svr.Spec
open Svr.Semantics Svr.Rust

def ReturnedView (l : Layout) (ty : Range) : Prop :=
  l.returnsRef = true ∧ l.roots.isEmpty = false ∧ 0 < l.tail.length ∧
    l.outputs = ⟨0, l.tail.length - 1⟩ :: List.replicate l.tail.length ty

instance (l : Layout) (ty : Range) : Decidable (ReturnedView l ty) := by
  unfold ReturnedView; infer_instance

def ownerCells (l : Layout) (r : Store) : List Int :=
  (List.range l.tail.length).map fun i => r (1 + i)

theorem ReturnedView.chosen {l : Layout} {ty : Range} {r : Store}
    (view : ReturnedView l ty) (fitsResult : fits r 0 l.outputs) :
    ∃ i : Nat, i < (ownerCells l r).length ∧ r 0 = i := by
  obtain ⟨_, _, pos, result⟩ := view
  rw [result] at fitsResult
  obtain ⟨lo, hi, _⟩ := fitsResult
  change 0 ≤ r 0 at lo
  change r 0 ≤ (l.tail.length : Int) - 1 at hi
  refine ⟨(r 0).toNat, ?_, ?_⟩
  · simp only [ownerCells, List.length_map, List.length_range]
    omega
  · omega

end Svr.Spec
