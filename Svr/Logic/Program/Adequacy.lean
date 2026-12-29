import Svr.Logic.Program.Contract
import Noel.Program.Adequacy
import Alaya.Language.Audit

/-! Boot the authoritative heap and the caller's full fragment together.
This yields total correctness for any compatible heap, with a concrete
inhabited initial heap for each input. -/
namespace Svr.Logic.Spatial
open Svr.Semantics.Boundary
open Noel Ghost Jingle.Std Connectives
open scoped Noel.Logic
open Svr.Link Svr.Spec

def initial (p : Port) : Env :=
  if p.retains then Heap.Map.empty.set p.key.allocation (some p.before) else .empty

theorem compatible (p : Port) : Compatible (initial p) p := by
  intro keep
  simp [initial,keep]

section Boot
variable [m : Model]

private abbrev authority (h : Env) : resources.User :=
  component heapName (Heap.authority h)

private theorem boot (h : Env) (p : Port) (ok : Compatible h p) :
    ∃ u : resources.User, RA.valid (RA.op (authority h) u) ∧
      (Vault.userOwn (s := resources) u ⊢ₙ pre p) := by
  unfold pre
  split
  · rename_i keep
    let share := Heap.fragment p.key.allocation 1 p.before
    refine ⟨component heapName share, ?_, (own_plain (s := resources) heapName share).to_bi.mpr⟩
    unfold authority
    rw [component_op]
    exact (component_valid (s := resources) heapName _).mpr (Heap.full_valid (ok keep))
  · refine ⟨RA.unit, ?_, BIAffine.drop⟩
    rw [RA.unit_r]
    exact (component_valid (s := resources) heapName _).mpr (Heap.authority_valid h)

/-- There is a genuine split into pool, authority and client ownership. -/
theorem inhabit (h : Env) (p : Port) (ok : Compatible h p) :
    ∃ r, ((Vault.model resources).pool ⊤ ∗ₙ world.state h ∗ₙ pre p).holds r := by
  obtain ⟨u, valid, fragment⟩ := boot h p ok
  refine ⟨⟨_, Vault.start_valid valid⟩, ?_⟩
  have state : Vault.userOwn (s := resources) (authority h) ⊢ₙ world.state h :=
    (own_plain (s := resources) heapName (Heap.authority h)).to_bi.mpr
  have split := (ownUser_op (s := resources) (authority h) u).to_bi.mpr
  exact BI.sep_mono_right (Complete.trans split (BI.sep_mono state fragment))
    _ (Vault.start_pool (Vault.denote (s := resources)) valid)

end Boot

/-- The public statement quantifies over every ghost layout containing
our heap and lifetime roles, every mask and every external resource frame. -/
def FrameTheorem (image : Svr.Semantics.Image) (api : PublicSpec) : Prop :=
  ∀ [_m : Model], Framed image api

def Total (image : Svr.Semantics.Image) (api : PublicSpec) : Prop :=
  ∀ key s, api.contract.pre s → ∀ h, Compatible h (port key image s) →
    lang.Total (.begin key image s) h (fun r => Execution image s r ∧ api.contract.post s r)

variable {image : Svr.Semantics.Image} {api : PublicSpec}

theorem frameTheorem (p : Provides image api) : FrameTheorem image api :=
  fun [_] => framed p

theorem total (frame : FrameTheorem image api) : Total image api := by
  intro key s input h ok
  letI : Model := standardModel
  obtain ⟨r, hr⟩ := inhabit h (port key image s) ok
  refine total_adequacy (Vault.model resources) world ⟨r, ?_⟩
  have proof := frame key s emp ⊤
  unfold Pre at proof
  rw [(BI.pure_emp input).to_eq, BI.emp_sep.to_eq, BI.sep_emp.to_eq] at proof
  refine BI.sep_mono_right (BI.sep_mono_right (Complete.trans proof (mono ?_))) _ hr
  intro v
  exact Complete.trans BI.sep_emp.mp
    (Complete.trans (BI.sep_mono_right BIAffine.drop) BI.sep_emp.mp)

theorem Total.fromInitial (t : Total image api) (key : Allocation) (s : Values)
    (input : api.contract.pre s) :
    lang.Total (.begin key image s) (initial (port key image s))
      (fun r => Execution image s r ∧ api.contract.post s r) :=
  t key s input _ (compatible _)

/-- Read the functional result from progress and well-foundedness of
the actual thread pool. This works even if a step may spawn threads. -/
theorem outcome {e : Expr} {h : Env} {φ : Values → Prop}
    (t : lang.Total e h φ) : ∃ r, φ r := by
  suffices aux : ∀ x : lang.Config, Acc lang.Descends x →
      ∀ a ts env, x = (a :: ts,env) → lang.Reach [e] h (a :: ts) env → ∃ r, φ r by
    exact aux _ t.terminates e [] h rfl .refl
  intro x acc
  induction acc with
  | intro x _ ih =>
    intro a ts env eq reach
    subst x
    rcases t.progress reach a (by simp) with ⟨r,value⟩ | ⟨d,u,fs,step⟩
    · exact ⟨r,t.result reach value⟩
    · have next : lang.PoolStep (a :: ts) env (d :: (ts ++ fs)) u :=
        Noel.Language.PoolStep.schedule [] ts step
      exact ih (d :: (ts ++ fs),u) next d (ts ++ fs) u rfl (.more reach next)

theorem Total.result (t : Total image api) (x : Values) (input : api.contract.pre x) :
    ∃ r, Execution image x r ∧ api.contract.post x r :=
  outcome (t.fromInitial ⟨0,0⟩ x input)

run_meta Alaya.Language.audit [``LifetimeLogic.Authority.fresh, ``LifetimeLogic.Authority.transition,
  ``LifetimeLogic.Authority.replay_frame, ``acquireAccount, ``Authorized.update, ``Observations.update,
  ``instruction, ``compute, ``Triple.step, ``Triple.bind, ``Instruction.call, ``WP.invoke,
  ``verified, ``frameTheorem, ``pureFrame, ``inhabit, ``total, ``Total.fromInitial,
  ``exclusive, ``outcome, ``Total.result]

end Svr.Logic.Spatial
