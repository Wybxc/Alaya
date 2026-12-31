import Svr.Logic.Memory.Dynamic
import Svr.Logic.Program.World

/-! Allocation changes the authoritative state and produces two separate
claims. Deallocation consumes them together. The guard may change, but
every valid compatible claim must stay admissible. -/
namespace Svr.Logic.Spatial
open Svr.Semantics.Radium Memory Noel Ghost
open scoped Noel.Logic

variable {h t : Heap} {x : HeapSlot} {v : Value} {P : Value → Prop} {F G : Footprint}

theorem createChange (created : x.Created h t v) (property : P v)
    (admit : G x.ticket ∧ G (x.data P))
    (frame : ∀ a, F a → a.holds h → G a) :
    Changes ((Piece.auth h).join (executing h F))
      ((Piece.auth t).join ((executing t G).join (x.piece P))) := by
  refine Piece.update (Piece.valid_join.mpr ⟨Piece.valid_single.mpr rfl,
      HeapSlot.valid.mpr ⟨v,created.owned,property⟩,?_⟩)
    (Piece.join_allows.mpr ⟨Piece.single_allows.mpr trivial,HeapSlot.authority⟩) ?_
  · rw [executing,HeapSlot.piece,Piece.disjoint_join,Piece.disjoint_single,Piece.disjoint_single,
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

theorem releaseChange (freed : x.Freed h t) (owned : x.Owns h v)
    (frame : ∀ a, F a → (x.piece P).allows (.asset a) → a.holds h → G a) :
    Changes ((Piece.auth h).join ((executing h F).join (x.piece P)))
      ((Piece.auth t).join (executing t G)) := by
  refine Piece.update (Piece.valid_single.mpr rfl) (Piece.single_allows.mpr trivial) ?_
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

end Svr.Logic.Spatial
