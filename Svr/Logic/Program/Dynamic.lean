import Svr.Logic.Memory.Dynamic
import Svr.Logic.Program.World

/-! Allocation changes the authoritative state and produces two separate
claims. Deallocation consumes them together. The guard may change, but
every valid compatible claim must stay admissible. -/
namespace Svr.Logic.Spatial
open Svr.Semantics.Radium Memory Noel Ghost Jingle.Std MaskedUpdate
open scoped Noel.Logic

variable {h t : Heap} {x : HeapSlot} {v : Value} {P : Value → Prop} {F G : Footprint}

def reservation (valid : Heap → Prop) (F : Footprint) : Piece :=
  Piece.single (.stack valid F)

variable {pre post : Heap → Prop}

theorem createChange (created : x.Created h t v) (property : P v) (remaining : post t)
    (admit : G x.ticket ∧ G (x.data P))
    (frame : ∀ a, F a → a.holds h → G a) :
    Changes ((Piece.auth h).join (reservation pre F))
      ((Piece.auth t).join ((reservation post G).join (x.piece P))) := by
  refine Piece.update (Piece.valid_join.mpr ⟨Piece.valid_single.mpr remaining,
      HeapSlot.valid.mpr ⟨v,created.owned,property⟩,?_⟩)
    (Piece.join_allows.mpr ⟨Piece.single_allows.mpr trivial,HeapSlot.authority⟩) ?_
  · rw [reservation,HeapSlot.piece,Piece.disjoint_join,Piece.disjoint_single,Piece.disjoint_single,
      Piece.single_allows,Piece.single_allows]
    exact admit
  · intro c ok free old
    have compatible := Piece.single_allows.mp free
    cases c with
    | authority => exact False.elim ok
    | stack => exact False.elim compatible
    | asset a =>
      obtain ⟨kept,apart⟩ := created.frame (a := a) old P
      exact ⟨kept,Piece.join_allows.mpr
        ⟨Piece.single_allows.mpr (frame a compatible old),HeapSlot.allows.mpr apart⟩⟩

theorem releaseChange (freed : x.Freed h t) (owned : x.Owns h v) (remaining : post t)
    (frame : ∀ a, F a → (x.piece P).allows (.asset a) → a.holds h → G a) :
    Changes ((Piece.auth h).join ((reservation pre F).join (x.piece P)))
      ((Piece.auth t).join (reservation post G)) := by
  refine Piece.update (Piece.valid_single.mpr remaining) (Piece.single_allows.mpr trivial) ?_
  intro c ok free old
  obtain ⟨guard,apart⟩ := Piece.join_allows.mp free
  have compatible := Piece.single_allows.mp guard
  cases c with
  | authority => exact False.elim ok
  | stack => exact False.elim compatible
  | asset a =>
    obtain ⟨ticket,data⟩ := HeapSlot.allows.mp apart
    exact ⟨freed.frame owned ticket data old,Piece.single_allows.mpr (frame a compatible apart old)⟩

/-- The byte claim may later be split into fields or weakened to a
predicate describing uninitialized storage. The ticket stays unique. -/
theorem blockOwn [Model] (x : HeapSlot) (P : Value → Prop) :
    Memory.owns resources (x.piece P) =
      (allocation resources x.id x.base x.layout.size .heap ∗ₙ
        asset resources (x.data P)) := Memory.owns_join.symm

theorem inspectBlock [Model] (h : Heap) (x : HeapSlot) (P : Value → Prop) :
    interp resources h ∗ₙ allocation resources x.id x.base x.layout.size .heap ∗ₙ
        asset resources (x.data P) ⊢ₙ Connectives.pure (∃ v, x.Owns h v ∧ P v) := by
  rw [← blockOwn]
  exact Complete.trans (Memory.lookup h _) (BI.pure_mono HeapSlot.valid.mp)

open Svr.Semantics.Boundary
open Svr.Semantics (ofFields)
variable [m : Model] {n : Nat} {E : CoPset}

def obtained (n : Nat) (l : Layout) (v : Value) (r : Output) : SpatialProp :=
  Noel.someOf fun x : HeapSlot =>
    Connectives.pure (x.layout = l ∧ r = ⟨ofFields [Handle.observe x.loc],some (pointerBytes x.loc)⟩) ∗ₙ
      space n ∗ₙ Memory.owns resources (x.piece (· = v))

theorem create (l : Layout) (v : Value) (ok : l.wellFormed)
    (width : v.length = l.size) (pos : 0 < l.size) :
    space (Heap.LayoutCost l + n) ⊢ₙ twp world E (.allocate l v) (obtained n l v) := by
  refine twp_primitive world (fun h => Room h (Heap.LayoutCost l + n)) rfl ?_ ?_ ?_
  · intro h
    exact Complete.trans (Memory.lookup h _) (BI.pure_mono Piece.valid_single.mp)
  · intro h room
    obtain ⟨x,t,_,made,_⟩ := HeapSlot.create (room.mono (Nat.le_add_right _ n)) ok width pos
    exact ⟨_,_,_,Physical.allocate made⟩
  · intro h room e t fs step
    cases step with
    | allocate ran =>
      obtain ⟨x,u,layout,made,c⟩ := HeapSlot.create (room.mono (Nat.le_add_right _ n)) ok width pos
      cases Option.some.inj (ran.symm.trans made)
      have budget : Room t n := by
        have bound := c.fresh.room
        rw [layout] at bound
        unfold Room at *
        omega
      have change := createChange (pre := (Room · (Heap.LayoutCost l + n))) (post := (Room · n))
        (F := fun _ => True) (G := fun _ => True) (P := (· = v)) c rfl budget
        ⟨trivial,trivial⟩ (fun _ _ _ => trivial)
      refine ⟨_,rfl,rfl,Complete.trans (Memory.update change)
        (Complete.trans (basic_to_shift (E := E)) (MaskedUpdate.mono (BI.sep_mono_right ?_)))⟩
      refine Complete.trans ?_ (BI.exists_intro x)
      rw [← Memory.owns_join]
      exact Complete.trans BI.emp_sep.mpr (BI.sep_mono_left (BI.pure_intro ⟨layout,rfl⟩))

theorem release (x : HeapSlot) (P : Value → Prop) :
    space n ∗ₙ Memory.owns resources (x.piece P) ⊢ₙ
      twp world E (.release x.loc x.layout) (fun r =>
        Connectives.pure (r = ⟨ofFields [],none⟩) ∗ₙ space n) := by
  rw [space,Memory.owns_join]
  refine twp_primitive world (fun h => Room h n ∧ ∃ v, x.Owns h v) rfl ?_ ?_ ?_
  · intro h
    refine Complete.trans (Memory.lookup h _) (BI.pure_mono fun valid => ?_)
    obtain ⟨room,owned,_⟩ := Piece.valid_join.mp valid
    obtain ⟨w,live,_⟩ := HeapSlot.valid.mp owned
    exact ⟨Piece.valid_single.mp room,w,live⟩
  · rintro h ⟨_,w,live⟩
    obtain ⟨t,freed,_⟩ := live.release
    exact ⟨_,_,_,Physical.release freed⟩
  · rintro h ⟨room,w,live⟩ e t fs step
    cases step with
    | release ran =>
      obtain ⟨u,freed,f⟩ := live.release
      cases Option.some.inj (ran.symm.trans freed)
      have budget : Room t n := by
        have bound := f.high
        unfold Room at *
        omega
      have change := releaseChange (pre := (Room · n)) (post := (Room · n))
        (F := fun _ => True) (G := fun _ => True) (P := P) f live budget
        (fun _ _ _ _ => trivial)
      exact ⟨_,rfl,rfl,Complete.trans (Memory.update change)
        (Complete.trans (basic_to_shift (E := E)) (MaskedUpdate.mono
          (BI.sep_mono_right (Complete.trans BI.emp_sep.mpr (BI.sep_mono_left (BI.pure_intro rfl))))))⟩

end Svr.Logic.Spatial
