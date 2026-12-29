import Svr.Logic.Program.Adequacy
import Svr.Logic.MutRef.Field

/-! An escaped view retains the actual list of addresses and a pending
index. Loading, storing and releasing use the same physical operations
and the same frame condition as an instruction inside a function. -/
namespace Svr.Logic.Spatial
open Svr.Semantics.Boundary
open Svr.Semantics (Fields Field loadFields)
open Svr.Rust (ScalarType)
open Noel Ghost Jingle.Std Connectives MaskedUpdate
open scoped Noel.Logic

variable [model : Model] {E : CoPset}
  {k : Allocation} {fs : Fields} {ts : List ScalarType} {xs : List Int}
  {i : Nat} {view : Option Nat} {ty : ScalarType}

abbrev loan (key : Allocation) (fields : Fields) (types : List ScalarType)
    (vs : List Int) (index : Nat) := contents key fields types vs (some index)

abbrev returned (key : Allocation) (fields : Fields) (types : List ScalarType)
    (vs : List Int) := contents key fields types vs none

private theorem openContents {Q : SpatialProp}
    (use : ∀ h, Memory.Ready h fs → fs.map Field.type = ts → loadFields h fs = some xs →
      own k ⟨k.generation,fs,h,view⟩ ⊢ₙ Q) : contents k fs ts xs view ⊢ₙ Q := by
  refine BI.exists_elim fun h => ?_
  refine BI.pure_elim (Memory.Ready h fs ∧ fs.map Field.type = ts ∧ loadFields h fs = some xs)
    (Complete.trans (BI.sep_mono_right BIAffine.drop) BI.sep_emp.mp) fun ok => ?_
  exact Complete.trans (Complete.trans (BI.sep_mono_left BIAffine.drop) BI.emp_sep.mp)
    (use h ok.1 ok.2.1 ok.2.2)

private theorem closeContents {h : Svr.Semantics.Radium.Heap}
    (ready : Memory.Ready h fs) (typed : fs.map Field.type = ts) (stored : loadFields h fs = some xs) :
    own k ⟨k.generation,fs,h,view⟩ ⊢ₙ contents k fs ts xs view := by
  unfold contents
  refine Complete.trans ?_ (BI.exists_intro h)
  exact Complete.trans BI.emp_sep.mpr (BI.sep_mono_left (BI.pure_intro ⟨ready,typed,stored⟩))

theorem read {z : Int} (atIndex : xs[i]? = some z) :
    loan k fs ts xs i ⊢ₙ twp world E (.read k i) (fun r =>
      Connectives.pure (Svr.Semantics.Values.get r 0 = z) ∗ₙ loan k fs ts xs i) := by
  refine openContents ?_
  intro h ready typed stored
  have loaded := Memory.readAt stored atIndex
  refine twp_primitive world
    (fun env => env.lookup k.allocation = some ⟨k.generation,fs,h,some i⟩)
    rfl (fun env => Heap.lookup heapName env _ _ _) ?_ ?_
  · intro env ok
    exact ⟨_,_,_,Physical.read ok loaded⟩
  · intro env ok t env' forks move
    cases move with
    | read found step =>
      cases Option.some.inj (ok.symm.trans found)
      cases Option.some.inj (loaded.symm.trans step)
      refine ⟨_,rfl,rfl,Complete.trans ?_ BI.fupd_intro⟩
      exact BI.sep_mono_right (Complete.trans BI.emp_sep.mpr
        (BI.sep_mono (BI.pure_intro rfl) (closeContents ready typed stored)))

theorem write (atIndex : ts[i]? = some ty) (z : Int) (valid : ty.lo ≤ z ∧ z ≤ ty.hi) :
    loan k fs ts xs i ⊢ₙ twp world E (.write k i z) (fun _ => loan k fs ts (xs.set i z) i) := by
  refine openContents ?_
  intro h ready typed stored
  obtain ⟨x,u,field,store,live,after,_⟩ :=
    Memory.writeAt ready stored (i := i) (by rw [typed]; exact atIndex) valid
  refine twp_primitive world
    (fun env => env.lookup k.allocation = some ⟨k.generation,fs,h,some i⟩)
    rfl (fun env => Heap.lookup heapName env _ _ _) ?_ ?_
  · intro env ok
    exact ⟨_,_,_,Physical.write ok field store⟩
  · intro env ok t env' forks move
    cases move with
    | write found other step =>
      cases Option.some.inj (ok.symm.trans found)
      cases Option.some.inj (field.symm.trans other)
      cases Option.some.inj (store.symm.trans step)
      refine ⟨_,rfl,rfl,?_⟩
      refine Complete.trans (Heap.store heapName ok ⟨k.generation,fs,u,some i⟩)
        (Complete.trans (basic_to_shift (E := E)) ?_)
      exact MaskedUpdate.mono (BI.sep_mono_right (closeContents live typed after))

theorem release (bound : i < xs.length) :
    loan k fs ts xs i ⊢ₙ twp world E (.release k i)
      (fun r => Connectives.pure (r = readField xs i) ∗ₙ returned k fs ts xs) := by
  refine openContents ?_
  intro h ready typed stored
  refine twp_primitive world
    (fun env => env.lookup k.allocation = some ⟨k.generation,fs,h,some i⟩)
    rfl (fun env => Heap.lookup heapName env _ _ _) ?_ ?_
  · intro env ok
    exact ⟨_,_,_,Physical.release ok stored bound⟩
  · intro env ok t env' forks move
    cases move with
    | release found step _ =>
      cases Option.some.inj (ok.symm.trans found)
      cases Option.some.inj (stored.symm.trans step)
      refine ⟨_,rfl,rfl,?_⟩
      refine Complete.trans (Heap.store heapName ok ⟨k.generation,fs,h,none⟩)
        (Complete.trans (basic_to_shift (E := E)) ?_)
      exact MaskedUpdate.mono (BI.sep_mono_right (Complete.trans BI.emp_sep.mpr
        (BI.sep_mono (BI.pure_intro rfl) (closeContents ready typed stored))))

omit model in
theorem read_iff {env : Env} :
    lang.Reducible (.read k i) env ↔
      ∃ fields h z, env.lookup k.allocation = some ⟨k.generation,fields,h,some i⟩ ∧
        Svr.Semantics.Fields.load h fields i = some z := by
  constructor
  · rintro ⟨_,_,_,step⟩
    cases step with
    | read found loaded => exact ⟨_,_,_,found,loaded⟩
  · rintro ⟨_,_,_,found,loaded⟩
    exact ⟨_,_,_,Physical.read found loaded⟩

omit model in
theorem no_double_release {env : Env} {h : Svr.Semantics.Radium.Heap}
    (done : env.lookup k.allocation = some ⟨k.generation,fs,h,none⟩) :
    ¬lang.Reducible (.release k i) env := by
  rintro ⟨_,_,_,step⟩
  cases step with
  | release present => cases Option.some.inj (done.symm.trans present)

omit model in
theorem stale_write {z : Int} {env : Env} {a : Owner}
    (present : env.lookup k.allocation = some a) (stale : a.generation ≠ k.generation) :
    ¬lang.Reducible (.write k i z) env := by
  rintro ⟨_,_,_,step⟩
  cases step with
  | write found => exact stale (congrArg Owner.generation (Option.some.inj (present.symm.trans found)))

theorem writeRelease (atType : ts[i]? = some ty) (bound : i < xs.length)
    (z : Int) (valid : ty.lo ≤ z ∧ z ≤ ty.hi) (F : SpatialProp) :
    loan k fs ts xs i ∗ₙ F ⊢ₙ twp world E (.write k i z) (fun _ =>
      twp world E (.release k i) (fun r =>
        (Connectives.pure (Svr.Semantics.Values.get r 0 = z) ∗ₙ returned k fs ts (xs.set i z)) ∗ₙ F)) := by
  refine Complete.trans (BI.sep_mono_left (write atType z valid)) (twp_post_frame world ?_)
  intro _
  have h := release (k := k) (fs := fs) (ts := ts) (E := E) (xs := xs.set i z) (i := i) (by simpa using bound)
  refine Complete.trans (BI.sep_mono_left h) (twp_post_frame world ?_)
  intro r
  refine BI.sep_mono_left (BI.sep_mono_left (BI.pure_mono ?_))
  intro equal
  rw [equal]
  simp [readField, bound, Svr.Semantics.ofFields, Svr.Semantics.Values.get]

theorem readModifyRelease {old : Int} (atType : ts[i]? = some ty)
    (atIndex : xs[i]? = some old) (change : Int → Int)
    (valid : ty.lo ≤ change old ∧ change old ≤ ty.hi) (F : SpatialProp) :
    loan k fs ts xs i ∗ₙ F ⊢ₙ twp world E (.read k i) (fun before =>
      twp world E (.write k i (change (Svr.Semantics.Values.get before 0))) (fun _ =>
        twp world E (.release k i) (fun r =>
          (Connectives.pure (Svr.Semantics.Values.get r 0 = change old) ∗ₙ returned k fs ts (xs.set i (change old))) ∗ₙ F))) := by
  refine Complete.trans (BI.sep_mono_left (read atIndex)) (twp_post_frame world ?_)
  intro before
  refine BI.pure_elim (Svr.Semantics.Values.get before 0 = old) ?_ fun eq => ?_
  · exact Complete.trans (BI.sep_mono_right BIAffine.drop) (Complete.trans BI.sep_emp.mp
      (Complete.trans (BI.sep_mono_right BIAffine.drop) BI.sep_emp.mp))
  rw [(BI.pure_emp eq).to_eq, BI.emp_sep.to_eq, eq]
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp atIndex
  exact writeRelease atType bound _ valid F

run_meta Alaya.Language.audit [``read, ``read_iff, ``writeRelease, ``readModifyRelease,
  ``no_double_release, ``stale_write]

end Svr.Logic.Spatial
