import Svr.Spec.Public
import Svr.Semantics.Representation

/-! The first output selects a typed subobject. Other fields of the owner
keep their own types and declaration-order positions. -/
namespace Svr.Spec
open Svr.Semantics Svr.Rust

def ReturnedView (l : Signature) (ty : ScalarType) : Prop :=
  l.returnsRef = true ∧ l.roots.isEmpty = false ∧ l.outputs.length = l.tail.length + 1 ∧
    ty.Representable ∧ l.result.target.scalars = [ty] ∧
    (∀ i ∈ l.projections, i < l.tail.length ∧ l.outputs[1+i]? = some ty)

instance (l : Signature) (ty : ScalarType) : Decidable (ReturnedView l ty) := by
  unfold ReturnedView; infer_instance

def ownerCells (l : Signature) (r : Values) : List Int :=
  (List.range l.tail.length).map fun i => r (1 + i)

theorem ReturnedView.chosen {l : Signature} {ty : ScalarType} {r : Values}
    (view : ReturnedView l ty) (allowed : allowedResult l.resultChoices (r 0)) :
    ∃ i : Nat, i < (ownerCells l r).length ∧ r 0 = i ∧ l.outputs[1+i]? = some ty := by
  rw [Signature.resultChoices, ite_eq_left view.1, allowedResult] at allowed
  obtain ⟨i,mem,eq⟩ := List.mem_map.mp allowed
  obtain ⟨bound,atType⟩ := view.2.2.2.2.2 i mem
  exact ⟨i, by simpa [ownerCells] using bound, eq.symm, atType⟩

end Svr.Spec
