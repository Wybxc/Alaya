import Svr.Logic.Program.Adequacy

/-! The returned capability names an already selected physical field.
Writing does not discharge it. Release returns the owner with an observation
of the value actually stored, which may differ from the entry value. -/
namespace Svr.Logic.Spatial
open Svr.Semantics.Boundary
open Noel Ghost Jingle.Std Connectives MaskedUpdate
open scoped Noel.Logic

variable [m : Model] {E : CoPset}

abbrev loan (k : Allocation) (xs : List Int) (v : View) : SpatialProp :=
  own k ⟨k.generation, xs, some v⟩

abbrev returned (k : Allocation) (xs : List Int) : SpatialProp :=
  own k ⟨k.generation, xs, none⟩

theorem write (k : Allocation) (xs : List Int) (v : View) (z : Int)
    (bound : v.index < xs.length) (fits : v.type.lo ≤ z ∧ z ≤ v.type.hi) :
    loan k xs v ⊢ₙ twp world E (.write k v z) (fun _ => loan k (xs.set v.index z) v) := by
  refine twp_primitive world
    (fun h => h.lookup k.allocation = some ⟨k.generation, xs, some v⟩)
    rfl (fun h => Heap.lookup heapName h _ _ _) ?_ ?_
  · intro h ok
    exact ⟨_, _, _, Physical.write ok bound fits.1 fits.2⟩
  · intro h ok t h' fs move
    cases move with
    | write found =>
      have e := Option.some.inj (found.symm.trans ok)
      cases Owner.mk.inj e with
      | intro _ eq =>
        cases eq.1
        refine ⟨_, rfl, rfl, ?_⟩
        exact Complete.trans (Heap.store heapName ok ⟨k.generation, xs.set v.index z, some v⟩) basic_to_shift

theorem release (k : Allocation) (xs : List Int) (v : View) (bound : v.index < xs.length) :
    loan k xs v ⊢ₙ twp world E (.release k v)
      (fun r => Connectives.pure (r = readField xs v.index) ∗ₙ returned k xs) := by
  refine twp_primitive world
    (fun h => h.lookup k.allocation = some ⟨k.generation, xs, some v⟩)
    rfl (fun h => Heap.lookup heapName h _ _ _) ?_ ?_
  · intro h ok
    exact ⟨_, _, _, Physical.release ok bound⟩
  · intro h ok t h' fs move
    cases move with
    | release found =>
      have e := Option.some.inj (found.symm.trans ok)
      cases Owner.mk.inj e with
      | intro _ eq =>
        cases eq.1
        refine ⟨_, rfl, rfl, ?_⟩
        refine Complete.trans (Heap.store heapName ok ⟨k.generation, xs, none⟩)
          (Complete.trans (basic_to_shift (E := E)) ?_)
        exact MaskedUpdate.mono (BI.sep_mono_right
          (Complete.trans BI.emp_sep.mpr (BI.sep_mono_left (BI.pure_intro rfl))))

omit m in
theorem no_double_release {k : Allocation} {v : View} {h : Memory} {xs : List Int}
    (done : h.lookup k.allocation = some ⟨k.generation, xs, none⟩) :
    ¬lang.Reducible (.release k v) h := by
  rintro ⟨_, _, _, step⟩
  cases step with
  | release present => simp [done] at present

omit m in
theorem stale_write {k : Allocation} {v : View} {z : Int} {h : Memory} {a : Owner}
    (present : h.lookup k.allocation = some a) (stale : a.generation ≠ k.generation) :
    ¬lang.Reducible (.write k v z) h := by
  rintro ⟨_, _, _, step⟩
  cases step with
  | write found => exact stale (congrArg Owner.generation (Option.some.inj (present.symm.trans found)))

/-- After the field is chosen, every representable write has a legal
completion. The final observation and owner contents are both exposed. -/
theorem writeRelease (k : Allocation) (xs : List Int) (v : View) (bound : v.index < xs.length)
    (z : Int) (fits : v.type.lo ≤ z ∧ z ≤ v.type.hi) (F : SpatialProp) :
    loan k xs v ∗ₙ F ⊢ₙ twp world E (.write k v z) (fun _ =>
      twp world E (.release k v) (fun r =>
        (Connectives.pure (r 0 = z) ∗ₙ returned k (xs.set v.index z)) ∗ₙ F)) := by
  refine Complete.trans (BI.sep_mono_left (write k xs v z bound fits)) (twp_post_frame world ?_)
  intro _
  have h := release (E := E) k (xs.set v.index z) v (by simpa using bound)
  refine Complete.trans (BI.sep_mono_left h) (twp_post_frame world ?_)
  intro r
  refine BI.sep_mono_left (BI.sep_mono_left (BI.pure_mono ?_))
  intro equal
  rw [equal]
  simp [readField, bound]

run_meta Alaya.Language.audit [``writeRelease, ``no_double_release, ``stale_write]

end Svr.Logic.Spatial
