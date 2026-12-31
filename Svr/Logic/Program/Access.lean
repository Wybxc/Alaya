import Svr.Logic.Program.Spec
import Svr.Logic.Places.Ownership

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

theorem singleField (n : Nat) (x : Field) (z : Int) :
    (space n ∗ₙ field resources x z) =
      Memory.owns resources (.bundle (Room · n) [x] [z]) := by
  rw [space,field,Memory.owns_join,Piece.bundle,Piece.fields,Piece.fields,Piece.join_unit]
  rfl

/-- One physical mutation, including a read-modify-write. The guard is
established from the actual old bytes. The return and the heap update
must describe the same reduction for every possible transition. -/
private theorem mutate (e : Expr) (z out : Int) (valid : x.type.lo ≤ z ∧ z ≤ x.type.hi)
    (nonvalue : toVal e = none)
    (step : ∀ {h t}, x.load h = some v → x.store h z = some t →
      ∀ {d u fs}, Physical e h d u fs ↔
        d = .value ⟨Svr.Semantics.ofFields [out],none⟩ ∧ u = t ∧ fs = []) :
    space n ∗ₙ field resources x v ⊢ₙ twp world E e (fun r =>
      Connectives.pure (Svr.Semantics.Values.get r.observation 0 = out) ∗ₙ space n ∗ₙ field resources x z) := by
  simp only [singleField]
  refine twp_primitive world (fun h => Room h n ∧ Available h x ∧ x.load h = some v)
    nonvalue ?_ ?_ ?_
  · intro h
    refine Complete.trans (Memory.lookup h _) (BI.pure_mono fun ok => ?_)
    obtain ⟨budget,ready,old⟩ := Piece.valid_bundle.mp ok
    refine ⟨budget,ready.valid x (by simp),?_⟩
    cases load : x.load h <;> simp [Svr.Semantics.loadFields,load] at old ⊢
    exact old
  · rintro h ⟨_,live,old⟩
    obtain ⟨t,w,_⟩ := Memory.store live valid
    exact ⟨_,_,_,(step old w).mpr ⟨rfl,rfl,rfl⟩⟩
  · rintro h ⟨budget,live,old⟩ d u forks move
    obtain ⟨t,w,after,loaded,kept,same⟩ := Memory.store live valid
    obtain ⟨rfl,rfl,rfl⟩ := (step old w).mp move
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

theorem write (z : Int) (valid : x.type.lo ≤ z ∧ z ≤ x.type.hi) :
    space n ∗ₙ field resources x v ⊢ₙ twp world E (.write x z) (fun r =>
      Connectives.pure (Svr.Semantics.Values.get r.observation 0 = z) ∗ₙ space n ∗ₙ field resources x z) := by
  refine mutate _ _ _ valid rfl ?_
  intro h t _ w d u fs
  constructor
  · intro step
    cases step with
    | write got =>
      cases Option.some.inj (got.symm.trans w)
      exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact Physical.write w

theorem rmw (op : Svr.Semantics.Rmw) (arg : Int)
    (supported : Svr.Semantics.Rmw.Supported x.type) (valid : x.type.lo ≤ arg ∧ arg ≤ x.type.hi) :
    space n ∗ₙ field resources x v ⊢ₙ twp world E (.rmw op x arg) (fun r =>
      Connectives.pure (Svr.Semantics.Values.get r.observation 0 = v) ∗ₙ
        space n ∗ₙ field resources x (op.next x.type v arg)) := by
  refine mutate _ _ _ (op.fits supported v valid) rfl ?_
  intro h t old w d u fs
  have exec := Svr.Semantics.Rmw.run_of supported valid old w
  constructor
  · intro step
    cases step with
    | rmw got =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (got.symm.trans exec))
      exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact Physical.rmw exec

/-- Observe a whole aggregate without duplicating any resources owned
by its value. The frame consists of exactly the refinement's extra assets. -/
theorem observeTyped {T : SemanticType SpatialProp} (p : TypedPlace T) (a : T.Refinement) :
    p.owns a ⊢ₙ twp world E (.observe p.slots) (fun r =>
      Connectives.pure (r.observation = Svr.Semantics.ofFields (T.repr a).data) ∗ₙ p.owns a) :=
  Complete.trans (BI.sep_mono_left (observe p.slots (T.repr a).data))
    (twp_post_frame world fun _ => BI.sep_assoc.mp)

/-- A scalar update consumes the old typed place. The replacement
carries its own range proof and determines the new refinement. -/
theorem writeTyped (old new : SemanticType.Bounded x.type) :
    space n ∗ₙ (TypedPlace.scalar resources x).owns old ⊢ₙ
      twp world E (.write x new.val) (fun r =>
        Connectives.pure (Svr.Semantics.Values.get r.observation 0 = new.val) ∗ₙ
        space n ∗ₙ (TypedPlace.scalar resources x).owns new) := by
  simp only [TypedPlace.scalar_owns]
  exact write new.val new.property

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
