import Svr.Logic.Program.Lifting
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

def Compatible (h : Memory) : Option Port → Prop
  | none => True
  | some p => h.lookup p.key.allocation = some p.before

def initial : Option Port → Memory
  | none => .empty
  | some p => Heap.Map.empty.set p.key.allocation (some p.before)

theorem compatible (p : Option Port) : Compatible (initial p) p := by
  cases p <;> simp [Compatible, initial]

section Boot
variable [m : Model]

private abbrev authority (h : Memory) : resources.User :=
  component heapName (Heap.authority h)

private theorem boot (h : Memory) (p : Option Port) (ok : Compatible h p) :
    ∃ u : resources.User, RA.valid (RA.op (authority h) u) ∧
      (Vault.userOwn (s := resources) u ⊢ₙ pre p) := by
  cases p with
  | none =>
    refine ⟨RA.unit, ?_, BIAffine.drop⟩
    rw [RA.unit_r]
    exact (component_valid (s := resources) heapName _).mpr (Heap.authority_valid h)
  | some p =>
    let share := Heap.fragment p.key.allocation 1 p.before
    refine ⟨component heapName share, ?_, (own_plain (s := resources) heapName share).to_bi.mpr⟩
    unfold authority
    rw [component_op]
    exact (component_valid (s := resources) heapName _).mpr (Heap.full_valid ok)

/-- There is a genuine split into pool, authority and client ownership. -/
theorem inhabit (h : Memory) (p : Option Port) (ok : Compatible h p) :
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
    lang.Total (start key image s) h (fun r => Execution image s r ∧ api.contract.post s r)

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
    lang.Total (start key image s) (initial (port key image s))
      (fun r => Execution image s r ∧ api.contract.post s r) :=
  t key s input _ (compatible _)

run_meta Alaya.Language.audit [``LifetimeLogic.Authority.fresh, ``LifetimeLogic.Authority.transition,
  ``LifetimeLogic.Authority.replay_frame, ``acquireAccount, ``Authorized.update, ``Observations.update,
  ``liftAudited, ``frameTheorem, ``pureFrame, ``inhabit, ``total, ``Total.fromInitial,
  ``exclusive]

end Svr.Logic.Spatial
