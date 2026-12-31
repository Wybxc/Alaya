import Svr.Logic.Program.Function
import Svr.Logic.Places.Ownership

/-! Private scalar slots and arbitrary older allocations coexist. The stack
reservation admits every older asset disjoint from these slots. Reading
requires a separate points-to assertion. A write exchanges exactly this
assertion in the same frame-preserving update as the physical store. -/
namespace Svr.Logic.Spatial
open Svr.Semantics Svr.Rust Memory Noel Ghost Jingle.Std
open scoped Noel.Logic

def outside (f : Frame) (h : Radium.Heap) : Footprint := fun a => Survives h f.first a ∧ Outside f.fields a

namespace Indexed

variable {h t : Radium.Heap} {f : Frame} {x : Field} {v z : Int}

theorem transition {g : Frame} (keep : ∀ a, outside f h a → a.holds h → a.holds t ∧ outside g t a) :
    Changes ((Piece.auth h).join (executing h (outside f h)))
      ((Piece.auth t).join (executing t (outside g t))) := by
  refine Piece.update (Piece.valid_single.mpr rfl) (Piece.single_allows.mpr trivial) ?_
  intro c ok free old
  have allow := Piece.single_allows.mp free
  cases c with
  | authority => exact False.elim ok
  | stack => exact False.elim allow
  | asset a =>
    obtain ⟨kept,still⟩ := keep a allow old
    exact ⟨kept,Piece.single_allows.mpr still⟩

theorem preserve (same : t.active = h.active) (keep : ∀ a, outside f h a → a.holds h → a.holds t) :
    Changes ((Piece.auth h).join (executing h (outside f h)))
      ((Piece.auth t).join (executing t (outside f t))) :=
  transition fun a admit live => ⟨keep a admit live,admit.1.change same,admit.2⟩

/-- A separated cell cannot alias a private scalar slot of this activation. -/
theorem locate [Model] (f : Frame) (h : Radium.Heap) (x : Field) (v : Int) :
    Memory.owns resources (executing h (outside f h)) ∗ₙ field resources x v ⊢ₙ
      Connectives.pure (Available h x ∧ x.load h = some v ∧ outside f h (typed x v)) := by
  rw [field,Memory.owns_join]
  refine Complete.trans (own_valid _ _) (BI.pure_mono ?_)
  rintro ⟨u,ok⟩
  obtain ⟨eq,live,dis⟩ := Piece.valid_join.mp ok
  obtain rfl : u = h := Piece.valid_single.mp eq
  exact ⟨(valid_cell.mp live).1,(valid_cell.mp live).2,dis _ rfl _ rfl⟩

def withCell (f : Frame) (h : Radium.Heap) (x : Field) (v : Int) : Piece :=
  (executing h (outside f h)).join (.cell x v)

theorem writeChange (admitted : outside f h (typed x v)) (live : Available t x)
    (stored : x.load t = some z) (kept : Keeps h t [x]) (active : t.active = h.active) :
    Changes ((Piece.auth h).join (withCell f h x v)) ((Piece.auth t).join (withCell f t x z)) := by
  have next : outside f t (typed x z) := ⟨admitted.1.change active,admitted.2⟩
  have ok : Piece.Valid t (withCell f t x z) :=
    Piece.valid_join.mpr ⟨Piece.valid_single.mpr rfl,valid_cell.mpr ⟨live,stored⟩,
      Piece.disjoint_single.mpr (Piece.single_allows.mpr next)⟩
  refine Piece.update ok (Piece.join_allows.mpr
    ⟨Piece.single_allows.mpr trivial,Piece.single_allows.mpr trivial⟩) ?_
  intro c auth allow value
  obtain ⟨guard,apart⟩ := Piece.join_allows.mp allow
  have condition := Piece.single_allows.mp guard
  cases c with
  | authority => exact False.elim auth
  | stack => exact False.elim condition
  | asset a =>
    have access : Outside [x] a := (fields_allow (xs := [x]) (zs := [v]) rfl a).mp
      (by rw [Piece.fields,Piece.fields,Piece.join_unit]; exact apart)
    refine ⟨kept.asset active access value,Piece.join_allows.mpr
      ⟨Piece.single_allows.mpr (show outside f t a from ⟨condition.1.change active,condition.2⟩),?_⟩⟩
    have aux := (fields_allow (xs := [x]) (zs := [z]) rfl a).mpr access
    rwa [Piece.fields,Piece.fields,Piece.join_unit] at aux

variable {b : Body} {c : Control} {s : Values} {e : Edge}

/-- A store through the data pointer cannot invalidate even a temporary
that will be read later in the same MIR block. -/
theorem unchanged (hold : Holds b f h c s) (apart : Outside f.fields (typed x v))
    (kept : Keeps h t [x]) (same : NoNewFields c e) : Holds b f t e.target s := by
  have separate : Disjoint [x] f.fields := Disjoint.symm (by
    rintro y hy _ h'
    obtain rfl := List.mem_singleton.mp h'
    exact apart y hy)
  have before := hold.same same
  refine ⟨hold.types,kept.ready separate hold.ready,?_,hold.old,hold.placed⟩
  intro j init
  obtain ⟨y,atY,read⟩ := before.known.field init
  have mem := List.mem_of_getElem? atY
  have eq := kept.load (fun a ha => separate a ha y mem) (hold.ready.valid y mem)
  simp [Fields.load,atY,eq,read]

theorem resolve {src : Index} (hold : Holds b f h c s)
    (initialized : ∀ i ∈ reads src.slot.base ++ (reads src.index ++ reads src.length), i ∈ c.storage.initialized)
    (base : (src.path s).project f.bases (src.index.eval s) = some x) (type : x.type = src.element)
    (valid : 0 ≤ src.index.eval s ∧ src.index.eval s < src.length.eval s) :
    src.resolve f h f.fields = some x := by
  have addr := hold.known.eval (e := src.slot.base) (fun j hj => initialized j (List.mem_append_left _ hj))
  have used : ∀ i ∈ reads src.index ++ reads src.length, i ∈ c.storage.initialized :=
    fun j hj => initialized j (List.mem_append_right _ hj)
  have idx := hold.known.eval (e := src.index) (fun j hj => used j (List.mem_append_left _ hj))
  have len := hold.known.eval (e := src.length) (fun j hj => used j (List.mem_append_right _ hj))
  unfold Index.path at base
  simp [Index.resolve,addr,base,type,idx,len,guard,valid]

end Indexed
end Svr.Logic.Spatial
