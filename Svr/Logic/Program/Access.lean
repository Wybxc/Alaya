import Svr.Logic.Program.Spec

/-! Client loads and stores on typed physical addresses. Reading needs
only the field. A write consumes the field and the sequential thread's
reservation, preserving its capacity and every independent fragment. -/
namespace Svr.Logic.Spatial
open Svr.Semantics.Boundary
open Svr.Semantics (Field Fields)
open Memory (Piece Available Room field)
open Noel Ghost Jingle.Std Connectives MaskedUpdate
open scoped Noel.Logic

variable [m : Model] {E : CoPset} {x : Field} {v : Int} {n : Nat}

theorem read (x : Field) (v : Int) :
    field resources x v ⊢ₙ twp world E (.read x) (fun r =>
      Connectives.pure (Svr.Semantics.Values.get r.observation 0 = v) ∗ₙ field resources x v) := by
  refine twp_primitive world (fun h => x.load h = some v) rfl ?_ ?_ ?_
  · intro h
    exact Complete.trans (Memory.lookup h _) (BI.pure_mono fun ok => (Memory.valid_cell.mp ok).2)
  · intro h ok
    exact ⟨_,_,_,Physical.read ok⟩
  · intro h ok t h' forks move
    cases move with
    | read got =>
      cases Option.some.inj (got.symm.trans ok)
      refine ⟨_,rfl,rfl,Complete.trans ?_ BI.fupd_intro⟩
      exact BI.sep_mono_right (Complete.trans BI.emp_sep.mpr (BI.sep_mono_left (BI.pure_intro rfl)))

theorem observe (xs : Fields) (vs : List Int) :
    Memory.fields resources xs vs ⊢ₙ twp world E (.observe xs) (fun r =>
      Connectives.pure (r.observation = Svr.Semantics.ofFields vs) ∗ₙ Memory.fields resources xs vs) := by
  refine twp_primitive world (fun h => Svr.Semantics.loadFields h xs = some vs) rfl ?_ ?_ ?_
  · intro h
    exact Complete.trans (Memory.fields_lookup h _ _) (BI.pure_mono And.right)
  · intro h ok
    exact ⟨_,_,_,Physical.observe ok⟩
  · intro h ok t h' forks move
    cases move with
    | observe got =>
      cases Option.some.inj (got.symm.trans ok)
      refine ⟨_,rfl,rfl,Complete.trans ?_ BI.fupd_intro⟩
      exact BI.sep_mono_right (Complete.trans BI.emp_sep.mpr (BI.sep_mono_left (BI.pure_intro rfl)))

private theorem one (n : Nat) (x : Field) (z : Int) :
    (space n ∗ₙ field resources x z) =
      Memory.owns resources (.bundle (Room · n) [x] [z]) := by
  rw [space,field,Memory.owns_join,Piece.bundle,Piece.fields,Piece.fields,Piece.join_unit]
  rfl

theorem write (z : Int) (valid : x.type.lo ≤ z ∧ z ≤ x.type.hi) :
    space n ∗ₙ field resources x v ⊢ₙ twp world E (.write x z) (fun r =>
      Connectives.pure (Svr.Semantics.Values.get r.observation 0 = z) ∗ₙ space n ∗ₙ field resources x z) := by
  simp only [one]
  refine twp_primitive world (fun h => Room h n ∧ Available h x) rfl ?_ ?_ ?_
  · intro h
    refine Complete.trans (Memory.lookup h _) (BI.pure_mono fun ok => ?_)
    obtain ⟨budget,ready,_⟩ := Piece.valid_bundle.mp ok
    exact ⟨budget,ready.valid x (by simp)⟩
  · rintro h ⟨_,live⟩
    obtain ⟨t,w,_⟩ := Memory.store live valid
    exact ⟨_,_,_,Physical.write w⟩
  · rintro h ⟨budget,live⟩ e t forks move
    cases move with
    | write got =>
      obtain ⟨u,w,after,loaded,kept,same⟩ := Memory.store live valid
      cases Option.some.inj (got.symm.trans w)
      have stable := Memory.shape_active same
      have good : Piece.Valid _ (.bundle (Room · n) [x] [z]) :=
        Piece.valid_bundle.mpr ⟨budget.restore stable,
          Memory.ready_cons.mpr ⟨after,Memory.Ready.nil _,by simp⟩,
          by simp [Svr.Semantics.loadFields,loaded]⟩
      refine ⟨_,rfl,rfl,Complete.trans (Memory.update (Piece.update good Piece.client ?_))
        (Complete.trans (basic_to_shift (E := E)) ?_)⟩
      · intro c ok allowed hc
        obtain ⟨a,rfl,guard⟩ := Piece.admits rfl c allowed ok
        have outside := (guard hc).2
        exact ⟨kept.asset stable outside hc,(Piece.bundle_allows rfl).mpr outside⟩
      · exact MaskedUpdate.mono (BI.sep_mono_right (Complete.trans BI.emp_sep.mpr
          (BI.sep_mono_left (BI.pure_intro rfl))))

omit m in
theorem read_iff {h : Svr.Semantics.Radium.Heap} :
    lang.Reducible (.read x) h ↔ ∃ z, x.load h = some z := by
  constructor
  · rintro ⟨_,_,_,step⟩
    cases step with
    | read got => exact ⟨_,got⟩
  · rintro ⟨_,got⟩
    exact ⟨_,_,_,Physical.read got⟩

end Svr.Logic.Spatial
