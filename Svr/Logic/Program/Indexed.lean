import Svr.Logic.Program.Function

/-! Private scalar slots and arbitrary older allocations coexist. The stack
reservation admits every older asset disjoint from these slots. Reading
requires a separate points-to assertion. A write exchanges exactly this
assertion in the same frame-preserving update as the physical store. -/
namespace Svr.Logic.Spatial
open Svr.Semantics Svr.Rust Memory Noel Ghost Jingle.Std
open scoped Noel.Logic

def outside (f : Frame) : Footprint := fun a => Older f.first a ∧ Outside f.fields a

namespace Indexed

variable {h t : Radium.Heap} {f : Frame} {x : Field} {v z : Int}

theorem preserve (keep : ∀ a, outside f a → a.holds h → a.holds t) :
    Changes ((Piece.auth h).join (executing h (outside f)))
      ((Piece.auth t).join (executing t (outside f))) := by
  refine Piece.update (Piece.valid_single.mpr rfl) (Piece.single_allows.mpr trivial) ?_
  intro c ok free old
  have allow := Piece.single_allows.mp free
  cases c with
  | authority => exact False.elim ok
  | stack => exact False.elim allow
  | asset a => exact ⟨keep a allow old,Piece.single_allows.mpr allow⟩

theorem localChange (k : Keeps h t f.fields) (active : t.active = h.active) :
    Changes ((Piece.auth h).join (executing h (outside f)))
      ((Piece.auth t).join (executing t (outside f))) :=
  preserve fun _ free prior => k.asset active free.2 prior

theorem close (h : Radium.Heap) (f : Frame) :
    Changes ((Piece.auth h).join (executing h (outside f)))
      ((Piece.auth (h.close f.first)).join (executing (h.close f.first) (outside f))) := by
  refine preserve ?_
  intro a allowed ok
  cases a with
  | bytes =>
    obtain ⟨r,p,q⟩ := ok
    exact ⟨r,p.close allowed.1,q⟩
  | allocation i =>
    simpa only [Asset.holds,Radium.Heap.active,
      Radium.Heap.close_old (show i < f.first from allowed.1)] using ok

/-- A separated cell cannot alias a private scalar slot of this activation. -/
theorem locate [Model] (f : Frame) (h : Radium.Heap) (x : Field) (v : Int) :
    Memory.owns resources (executing h (outside f)) ∗ₙ field resources x v ⊢ₙ
      Connectives.pure (Available h x ∧ x.load h = some v ∧ outside f (typed x v)) := by
  rw [field,Memory.owns_join]
  refine Complete.trans (own_valid _ _) (BI.pure_mono ?_)
  rintro ⟨u,ok⟩
  obtain ⟨eq,live,dis⟩ := Piece.valid_join.mp ok
  obtain rfl : u = h := Piece.valid_single.mp eq
  exact ⟨(valid_cell.mp live).1,(valid_cell.mp live).2,dis _ rfl _ rfl⟩

def withCell (f : Frame) (h : Radium.Heap) (x : Field) (v : Int) : Piece :=
  (executing h (outside f)).join (.cell x v)

theorem writeChange (admitted : outside f (typed x v)) (live : Available t x)
    (stored : x.load t = some z) (kept : Keeps h t [x]) (active : t.active = h.active) :
    Changes ((Piece.auth h).join (withCell f h x v)) ((Piece.auth t).join (withCell f t x z)) := by
  have next : outside f (typed x z) := admitted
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
      ⟨Piece.single_allows.mpr condition,?_⟩⟩
    have aux := (fields_allow (xs := [x]) (zs := [z]) rfl a).mpr access
    rwa [Piece.fields,Piece.fields,Piece.join_unit] at aux

theorem bounds (read : x.load h = some v) : x.type.lo ≤ v ∧ v ≤ x.type.hi := by
  obtain ⟨_,_,decode⟩ := Option.bind_eq_some_iff.mp read
  simp [ScalarType.decode,guard] at decode
  split at decode <;> simp_all [Option.bind_eq_some_iff] <;> grind

variable {b : Body} {c : Control} {s : Values} {e : Edge}

/-- A store through the data pointer cannot invalidate even a temporary
that will be read later in the same MIR block. -/
theorem unchanged (hold : Holds b f h c s) (apart : Outside f.fields (typed x v))
    (kept : Keeps h t [x]) (same : Same c e) : Holds b f t e.target s := by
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
    (initialized : ∀ i ∈ reads src.index ++ reads src.length, i ∈ c.storage.initialized)
    (base : f.bases[src.slot]? = some x) (type : x.type = src.element)
    (valid : 0 ≤ src.index.eval s ∧ src.index.eval s < src.length.eval s) :
    src.resolve f h f.fields = some (elementAt x (src.index.eval s)) := by
  have idx := hold.known.eval (e := src.index) (fun j hj => initialized j (List.mem_append_left _ hj))
  have len := hold.known.eval (e := src.length) (fun j hj => initialized j (List.mem_append_right _ hj))
  simp [Index.resolve,base,type,idx,len,guard,valid]

end Indexed
end Svr.Logic.Spatial
