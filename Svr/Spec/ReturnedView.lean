import Svr.Spec.Public
import Svr.Semantics.Representation

/-! A returned loan selects one cell of a nonempty homogeneous owner.
Its index is published before the final contents of the owner. The source
contract determines which of these cells the caller may receive. -/
namespace Svr.Spec
open Svr.Semantics Svr.Rust

def ReturnedView (l : Signature) (ty : ScalarType) : Prop :=
  l.returnsRef = true ∧ l.roots.isEmpty = false ∧ 0 < l.tail.length ∧
    l.outputs = ScalarType.index l.tail.length :: List.replicate l.tail.length ty ∧ ty.Representable

instance (l : Signature) (ty : ScalarType) : Decidable (ReturnedView l ty) := by
  unfold ReturnedView; infer_instance

def ownerCells (l : Signature) (r : Values) : List Int :=
  (List.range l.tail.length).map fun i => r (1 + i)

theorem ReturnedView.chosen {l : Signature} {ty : ScalarType} {r : Values}
    (view : ReturnedView l ty) (fitsResult : fits r 0 l.outputs) :
    ∃ i : Nat, i < (ownerCells l r).length ∧ r 0 = i := by
  obtain ⟨_, _, pos, result, _⟩ := view
  rw [result] at fitsResult
  obtain ⟨lo, hi, _⟩ := fitsResult
  change 0 ≤ r 0 at lo
  change r 0 ≤ (l.tail.length : Int) - 1 at hi
  refine ⟨(r 0).toNat, ?_, ?_⟩
  · simp only [ownerCells, List.length_map, List.length_range]
    omega
  · omega

private theorem fits_replicate {r : Values} {base n i : Nat} {ty : ScalarType}
    (ok : fits r base (List.replicate n ty)) (bound : i < n) :
    ty.lo ≤ r (base + i) ∧ r (base + i) ≤ ty.hi := by
  induction n generalizing base i with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ, fits] at ok
    cases i with
    | zero => exact ⟨ok.1, ok.2.1⟩
    | succ i =>
      rw [show base + i.succ = base + 1 + i by omega]
      exact ih ok.2.2 (Nat.lt_of_succ_lt_succ bound)

theorem ReturnedView.typed {l : Signature} {ty : ScalarType} {r : Values}
    (view : ReturnedView l ty) (fitsResult : fits r 0 l.outputs) :
    ∀ z ∈ ownerCells l r, ty.word.contains z = true := by
  obtain ⟨_, _, _, result, native⟩ := view
  rw [result, fits] at fitsResult
  intro z hz
  obtain ⟨i, bound, rfl⟩ := List.mem_map.mp hz
  exact native.encoded (fits_replicate fitsResult.2.2 (List.mem_range.mp bound))

end Svr.Spec
