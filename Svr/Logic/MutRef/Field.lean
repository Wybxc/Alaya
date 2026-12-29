import Svr.Logic.Memory.Selection

/-! A suspended projection still identifies its physical field, even for
a padded owner whose fields are in a different order in memory. -/
namespace Svr.Logic.Memory
open Svr.Semantics Svr.Rust

variable {h : Radium.Heap} {fields : Fields} {xs : List Int} {i : Nat} {z : Int}

theorem readAt (stored : loadFields h fields = some xs) (atIndex : xs[i]? = some z) :
    Fields.load h fields i = some z := by
  obtain ⟨len,reads⟩ := traverse.mp stored
  have bound := (List.getElem?_eq_some_iff.mp atIndex).choose
  rw [len] at bound
  have hx := List.getElem?_eq_getElem bound
  simp [Fields.load,hx,reads i _ hx,atIndex]

theorem writeAt {ty : ScalarType} (a : Ready h fields) (stored : loadFields h fields = some xs)
    (typed : (fields.map Field.type)[i]? = some ty) (valid : ty.lo ≤ z ∧ z ≤ ty.hi) :
    ∃ x t, fields[i]? = some x ∧ x.store h z = some t ∧ Ready t fields ∧
      loadFields t fields = some (xs.set i z) ∧ Keeps h t [x] := by
  rw [List.getElem?_map] at typed
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp typed
  obtain ⟨t,write,live,read,kept,_⟩ := store (a.valid x (List.mem_of_getElem? hx)) valid
  have sel : Selects fields [i] [x] := choose_iff.mp (by simp [chooseFields,hx])
  have ready := sel.restore a (ready_cons.mpr ⟨live, Ready.nil _, by simp⟩) kept
  refine ⟨x,t,hx,write,ready,?_,kept⟩
  obtain ⟨len,all⟩ := traverse.mp stored
  refine traverse.mpr ⟨by simp [len],?_⟩
  intro j y hy
  by_cases eq : i = j
  · subst j
    cases Option.some.inj (hx.symm.trans hy)
    have bound := (List.getElem?_eq_some_iff.mp hx).choose
    simp [read,len,bound]
  · have other := sel.other a hy (by simp [Ne.symm eq])
    rw [Keeps.load kept other (a.valid y (List.mem_of_getElem? hy)),all _ _ hy]
    simp [eq]

end Svr.Logic.Memory
