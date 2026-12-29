import Svr.Link.Provides
import Svr.Logic.Program.World
import Svr.Logic.Borrow.Noel

/-! Each CFG step updates its lifetime resources before advancing the
physical machine. The external heap is framed until the outer return
publishes the owner fields. -/
namespace Svr.Logic.Spatial
open Svr.Semantics.Boundary
open Noel Ghost Jingle.Std Connectives MaskedUpdate
open scoped Noel.Logic
open Svr.Link Svr.Spec

variable [m : Model] {E : CoPset} {Q : Values → SpatialProp}

omit m in
private theorem advance {c d : Svr.Semantics.Config} {es : Svr.Semantics.Events}
    (p : Option Port) (h : Svr.Semantics.Step c es d) :
    lang.PureStep (.active p c) (.active p d) where
  nonvalue := rfl
  progress _ := Physical.compute h
  unique := by
    intro s t s' fs move
    cases move with
    | compute other =>
      obtain rfl := (Svr.Semantics.deterministic h other).2
      exact ⟨rfl,rfl,rfl⟩
    | pureExit | commit => contradiction

private theorem before {P R : SpatialProp} {e : Expr}
    (update : P ⊢ₙ BasicUpdate.upd R) (next : R ⊢ₙ twp world E e Q) :
    P ⊢ₙ twp world E e Q :=
  Complete.trans update (Complete.trans (BasicUpdate.mono next)
    (Complete.trans basic_to_shift (fupd_twp world)))

/-- Follow the same trace for physical progress and permission updates.
A path with the authorization proofs erased cannot discharge this rule. -/
theorem liftAudited {c d : Svr.Semantics.Config} {gs hs : Accounts}
    (p : Option Port) (trace : Audited c gs d hs) (F : SpatialProp)
    (next : ownedAccounts resources hs ∗ₙ F ⊢ₙ twp world E (.active p d) Q) :
    ownedAccounts resources gs ∗ₙ F ⊢ₙ twp world E (.active p c) Q := by
  induction trace with
  | refl => exact next
  | cons step checked _ ih =>
    refine before (Complete.trans (BI.sep_mono_left checked.update) BasicUpdate.frame_right) ?_
    exact Complete.trans (ih next) (twp_pure_step world (advance p step))

omit m in
private theorem pureExit (r : Values) :
    lang.PureStep (.active none (.returning r [])) (.value r) where
  nonvalue := rfl
  progress _ := Physical.pureExit
  unique := by
    intro s t s' fs move
    cases move with
    | compute => contradiction
    | pureExit => exact ⟨rfl,rfl,rfl⟩

private theorem commit (p : Port) (r : Values) :
    own p.key p.before ⊢ₙ twp world E (.active (some p) (.returning r []))
      (fun v => Connectives.pure (v = r) ∗ₙ own p.key (p.after v)) := by
  refine twp_primitive world (fun h => h.lookup p.key.allocation = some p.before)
    rfl (fun h => Heap.lookup heapName h _ _ _) ?_ ?_
  · intro h ok
    exact ⟨_, _, _, Physical.commit ok⟩
  · intro h ok t h' fs move
    cases move with
    | compute => contradiction
    | commit =>
      refine ⟨r, rfl, rfl, ?_⟩
      refine Complete.trans (Heap.store heapName ok (p.after r)) (Complete.trans (basic_to_shift (E := E)) ?_)
      exact MaskedUpdate.mono (BI.sep_mono_right
        (Complete.trans BI.emp_sep.mpr (BI.sep_mono_left (BI.pure_intro rfl))))

theorem mono {e : Expr} {P : Values → SpatialProp} (f : ∀ v, P v ⊢ₙ Q v) :
    twp world E e P ⊢ₙ twp world E e Q :=
  Complete.trans BI.sep_emp.mpr (twp_post_frame world fun v => Complete.trans BI.sep_emp.mp (f v))

private theorem finish (p : Option Port) (r : Values) :
    pre p ⊢ₙ twp world E (.active p (.returning r []))
      (fun v => Connectives.pure (v = r) ∗ₙ post p v) := by
  cases p with
  | some p => exact commit p r
  | none =>
    refine Complete.trans ?_ (twp_pure_step world (pureExit r))
    refine Complete.trans ?_ (twp_return world r)
    exact Complete.trans BI.emp_sep.mpr (BI.sep_mono_left (BI.pure_intro rfl))

def Pre (key : Allocation) (image : Svr.Semantics.Image) (api : PublicSpec) (s : Values) : SpatialProp :=
  Connectives.pure (api.contract.pre s) ∗ₙ pre (port key image s)

def Post (key : Allocation) (image : Svr.Semantics.Image) (api : PublicSpec) (s r : Values) : SpatialProp :=
  Connectives.pure (Execution image s r ∧ api.contract.post s r) ∗ₙ post (port key image s) r

variable {image : Svr.Semantics.Image} {api : PublicSpec}

theorem verified (provider : Provides image api) (key : Allocation) (s : Values) :
    Pre key image api s ⊢ₙ twp world E (start key image s) (Post key image api s) := by
  refine BI.pure_elim (api.contract.pre s)
    (Complete.trans (BI.sep_mono_right BIAffine.drop) BI.sep_emp.mp) fun input => ?_
  obtain ⟨r, execution, ok⟩ := provider.execute s input
  unfold Pre start
  rw [(BI.pure_emp input).to_eq, BI.emp_sep.to_eq]
  obtain ⟨loans, _, trace⟩ := execution.audited
  refine Complete.trans BI.emp_sep.mpr ?_
  refine before (Complete.trans (BI.sep_mono_left (acquireAccount execution.initial loans []))
    BasicUpdate.frame_right) ?_
  refine liftAudited _ (trace [] []) _ ?_
  rw [ownedAccounts, BI.emp_sep.to_eq]
  refine Complete.trans (finish _ r) (mono ?_)
  intro v
  exact BI.sep_mono_left (BI.pure_mono fun eq => eq.symm ▸ And.intro execution ok)

def Framed (image : Svr.Semantics.Image) (api : PublicSpec) : Prop :=
  ∀ (key : Allocation) (s : Values) (F : SpatialProp) (E : CoPset),
    Pre key image api s ∗ₙ F ⊢ₙ twp world E (start key image s) (fun r => Post key image api s r ∗ₙ F)

theorem framed (provider : Provides image api) : Framed image api :=
  fun key s F _ => Complete.trans (BI.sep_mono_left (verified provider key s)) (twp_frame world F)

/-- For a pure boundary the input and output resources both reduce to emp.
This includes calls, since the proof uses an execution of the linked code. -/
theorem pureFrame (provider : Provides image api) (pureABI : image.body.cfg.layout.roots = [])
    (key : Allocation) (s : Values) (input : api.contract.pre s) (F : SpatialProp) :
    F ⊢ₙ twp world E (start key image s)
      (fun r => Connectives.pure (api.contract.post s r) ∗ₙ F) := by
  have h := framed provider key s F E
  simp only [Pre, Post, Svr.Semantics.Boundary.port, pureABI, List.isEmpty, ↓reduceIte, pre, post,
    (BI.pure_emp input).to_eq, BI.emp_sep.to_eq, BI.sep_emp.to_eq] at h
  exact Complete.trans h (mono fun _ => BI.sep_mono_left (BI.pure_mono And.right))

end Svr.Logic.Spatial
