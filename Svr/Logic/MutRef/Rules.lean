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
  own k ⟨k.generation, v.type.word.pack xs, some v⟩

abbrev returned (k : Allocation) (ty : Svr.Rust.Range) (xs : List Int) : SpatialProp :=
  own k ⟨k.generation, ty.word.pack xs, none⟩

/-- A load returns the selected word and preserves the whole loan. -/
theorem read (k : Allocation) (xs : List Int) (v : View) {z : Int}
    (typed : ∀ x ∈ xs, v.type.word.contains x = true) (atIndex : xs[v.index]? = some z) :
    loan k xs v ⊢ₙ twp world E (.read k v) (fun r =>
      Connectives.pure (r 0 = z) ∗ₙ loan k xs v) := by
  have loaded := (v.type.word.readAt_pack xs v.index typed).trans atIndex
  refine twp_primitive world
    (fun h => h.lookup k.allocation = some ⟨k.generation, v.type.word.pack xs, some v⟩)
    rfl (fun h => Heap.lookup heapName h _ _ _) ?_ ?_
  · intro h ok
    exact ⟨_, _, _, Physical.read ok loaded⟩
  · intro h ok t h' fs move
    cases move with
    | read found step =>
      cases (Owner.mk.inj (Option.some.inj (found.symm.trans ok))).2.1
      cases Option.some.inj (step.symm.trans loaded)
      refine ⟨_, rfl, rfl, ?_⟩
      refine Complete.trans ?_ BI.fupd_intro
      exact BI.sep_mono_right
        (Complete.trans BI.emp_sep.mpr (BI.sep_mono_left (BI.pure_intro rfl)))

theorem write (k : Allocation) (xs : List Int) (v : View) (z : Int)
    (native : v.type.Representable) (bound : v.index < xs.length) (fits : v.type.lo ≤ z ∧ z ≤ v.type.hi) :
    loan k xs v ⊢ₙ twp world E (.write k v z) (fun _ => loan k (xs.set v.index z) v) := by
  have wrote := v.type.word.writeAt_pack xs v.index bound z (native.encoded fits)
  refine twp_primitive world
    (fun h => h.lookup k.allocation = some ⟨k.generation, v.type.word.pack xs, some v⟩)
    rfl (fun h => Heap.lookup heapName h _ _ _) ?_ ?_
  · intro h ok
    exact ⟨_, _, _, Physical.write ok fits.1 fits.2 wrote⟩
  · intro h ok t h' fs move
    cases move with
    | write found _ _ step =>
      cases (Owner.mk.inj (Option.some.inj (found.symm.trans ok))).2.1
      cases Option.some.inj (step.symm.trans wrote)
      refine ⟨_, rfl, rfl, ?_⟩
      exact Complete.trans (Heap.store heapName ok
        ⟨k.generation, v.type.word.pack (xs.set v.index z), some v⟩) basic_to_shift

theorem release (k : Allocation) (xs : List Int) (v : View) (bound : v.index < xs.length)
    (typed : ∀ z ∈ xs, v.type.word.contains z = true) :
    loan k xs v ⊢ₙ twp world E (.release k v)
      (fun r => Connectives.pure (r = readField xs v.index) ∗ₙ returned k v.type xs) := by
  have observed := v.observe_pack xs bound typed
  refine twp_primitive world
    (fun h => h.lookup k.allocation = some ⟨k.generation, v.type.word.pack xs, some v⟩)
    rfl (fun h => Heap.lookup heapName h _ _ _) ?_ ?_
  · intro h ok
    exact ⟨_, _, _, Physical.release ok observed⟩
  · intro h ok t h' fs move
    cases move with
    | release found step =>
      cases (Owner.mk.inj (Option.some.inj (found.symm.trans ok))).2.1
      cases Option.some.inj (step.symm.trans observed)
      refine ⟨_, rfl, rfl, ?_⟩
      refine Complete.trans (Heap.store heapName ok ⟨k.generation, v.type.word.pack xs, none⟩)
        (Complete.trans (basic_to_shift (E := E)) ?_)
      exact MaskedUpdate.mono (BI.sep_mono_right
        (Complete.trans BI.emp_sep.mpr (BI.sep_mono_left (BI.pure_intro rfl))))

omit m in
theorem read_iff {k : Allocation} {v : View} {h : Memory} :
    lang.Reducible (.read k v) h ↔
      ∃ data z, h.lookup k.allocation = some ⟨k.generation, data, some v⟩ ∧
        v.type.word.readAt data v.index = some z := by
  constructor
  · rintro ⟨_, _, _, step⟩
    cases step with
    | read found loaded => exact ⟨_, _, found, loaded⟩
  · rintro ⟨_, _, found, loaded⟩
    exact ⟨_, _, _, Physical.read found loaded⟩

omit m in
theorem no_double_release {k : Allocation} {v : View} {h : Memory} {data : Svr.Semantics.Radium.Chunk}
    (done : h.lookup k.allocation = some ⟨k.generation, data, none⟩) :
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
    (native : v.type.Representable) (typed : ∀ x ∈ xs, v.type.word.contains x = true)
    (z : Int) (fits : v.type.lo ≤ z ∧ z ≤ v.type.hi) (F : SpatialProp) :
    loan k xs v ∗ₙ F ⊢ₙ twp world E (.write k v z) (fun _ =>
      twp world E (.release k v) (fun r =>
        (Connectives.pure (r 0 = z) ∗ₙ returned k v.type (xs.set v.index z)) ∗ₙ F)) := by
  refine Complete.trans (BI.sep_mono_left (write k xs v z native bound fits)) (twp_post_frame world ?_)
  intro _
  have updated : ∀ x ∈ xs.set v.index z, v.type.word.contains x = true := by
    intro x member
    rcases List.mem_or_eq_of_mem_set member with old | rfl
    · exact typed x old
    · exact native.encoded fits
  have h := release (E := E) k (xs.set v.index z) v (by simpa using bound) updated
  refine Complete.trans (BI.sep_mono_left h) (twp_post_frame world ?_)
  intro r
  refine BI.sep_mono_left (BI.sep_mono_left (BI.pure_mono ?_))
  intro equal
  rw [equal]
  simp [readField, bound]

/-- The caller computes the new value from the physical load. A successful
release exposes exactly the modified word and preserves the caller's frame. -/
theorem readModifyRelease (k : Allocation) (xs : List Int) (v : View) {old : Int}
    (native : v.type.Representable) (typed : ∀ x ∈ xs, v.type.word.contains x = true)
    (atIndex : xs[v.index]? = some old) (change : Int → Int)
    (fits : v.type.lo ≤ change old ∧ change old ≤ v.type.hi) (F : SpatialProp) :
    loan k xs v ∗ₙ F ⊢ₙ twp world E (.read k v) (fun before =>
      twp world E (.write k v (change (before 0))) (fun _ =>
        twp world E (.release k v) (fun r =>
          (Connectives.pure (r 0 = change old) ∗ₙ returned k v.type (xs.set v.index (change old))) ∗ₙ F))) := by
  refine Complete.trans (BI.sep_mono_left (read k xs v typed atIndex)) (twp_post_frame world ?_)
  intro before
  refine BI.pure_elim (before 0 = old) ?_ fun eq => ?_
  · exact Complete.trans (BI.sep_mono_right BIAffine.drop) (Complete.trans BI.sep_emp.mp
      (Complete.trans (BI.sep_mono_right BIAffine.drop) BI.sep_emp.mp))
  rw [(BI.pure_emp eq).to_eq, BI.emp_sep.to_eq, eq]
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp atIndex
  exact writeRelease k xs v bound native typed _ fits F

run_meta Alaya.Language.audit [``read, ``read_iff, ``writeRelease, ``readModifyRelease,
  ``no_double_release, ``stale_write]

end Svr.Logic.Spatial
