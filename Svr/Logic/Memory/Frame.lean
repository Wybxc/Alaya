import Svr.Logic.Memory.Survival

/-! A frame may contain any number of independent claims. We check
preservation on every step, including entry, private writes and return. -/
namespace Svr.Logic.Memory
open Svr.Semantics Radium

abbrev Footprint := Asset → Prop

def Intact (F : Footprint) (h : Heap) := ∀ a, F a → a.holds h

def External (F : Footprint) (xs : Fields) := ∀ a, F a → Outside xs a

structure Framed (F : Footprint) (h : Heap) (f : Frame) : Prop where
  intact : Intact F h
  free : External F f.fields
  survives : ∀ a, F a → Survives h f.first a

variable {h t : Heap} {f : Frame} {F : Footprint}

theorem Asset.before {a : Asset} (ok : a.holds h) : Older h.blocks.length a := by
  cases a with
  | bytes =>
    obtain ⟨_,p,_⟩ := ok
    exact p.bound
  | allocation id =>
    obtain ⟨_,block,_⟩ := Option.bind_eq_some_iff.mp ok
    exact (List.getElem?_eq_some_iff.mp block).choose

theorem Framed.step (frame : Framed F h f) (kept : Keeps h t f.fields)
    (same : t.active = h.active) : Framed F t f :=
  { frame with
    intact := fun a ha => kept.asset same (frame.free _ ha) (frame.intact a ha)
    survives := fun a ha => (frame.survives a ha).change same }

theorem Framed.close (frame : Framed F h f) : Intact F (h.close f.span) := by
  intro a ha
  exact (frame.survives a ha).kept (frame.intact a ha)

theorem Entered.protect {b s xs} (entry : Entered b s h xs f t)
    (intact : Intact F h) (free : External F xs) : Framed F t f := by
  have prior : ∀ a, F a → Older f.first a := fun a ha => by rw [entry.first]; exact Asset.before (intact a ha)
  refine ⟨?_,?_,fun a ha => .inl (prior a ha)⟩
  · intro a ha
    have ok := intact a ha
    cases a with
    | bytes =>
      obtain ⟨v,p,q⟩ := ok
      exact ⟨v,entry.saved p (by simp),q⟩
    | allocation i =>
      have lt : i < f.first := prior _ ha
      rw [Asset.holds,← entry.restore,Heap.active,Heap.close_old (span := f.span) lt] at ok
      exact ok
  · intro a ha
    have ext := free a ha
    have old := prior a ha
    cases a with
    | bytes => exact entry.outside old ext
    | allocation i =>
      intro x hx empty
      rcases entry.origins x hx with mem | ⟨id,le,tag⟩
      · exact ext x mem empty
      · have lt : i < f.first := old
        change x.loc.provenance ≠ .alloc i
        rw [tag]
        simp; omega

end Svr.Logic.Memory
