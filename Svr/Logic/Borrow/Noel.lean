import Svr.Logic.Borrow.Execution
import LifetimeLogic.Noel

/-! The permission stack has one independent Noel resource per active
call. Calls allocate an identity after updating the caller's account.
Resume continues with the saved resource and the actual returned fields. -/
namespace Svr.Logic
open LifetimeLogic Noel Ghost Connectives
open scoped Noel.Logic

variable {σ : Signature} [InG σ (Authority.Role Permissions) (Authority.Resource Permissions)]

def ownedAccounts (σ : Signature)
    [InG σ (Authority.Role Permissions) (Authority.Resource Permissions)] : Accounts → iProp σ
  | [] => emp
  | a :: rest => (someOf fun k : Region => Authority.own k a.live) ∗ₙ ownedAccounts σ rest

/-- Acquire the root permissions using a fresh name disjoint from every
suspended activation, even when their source slots coincide. -/
theorem acquireAccount {ops : List Operation} {ps : Permissions} (initial : Trace [] ops ps)
    (loans : Svr.Spec.Schedule) (gs : Accounts) :
    ownedAccounts σ gs ⊢ₙ BasicUpdate.upd (ownedAccounts σ (⟨loans,ps⟩ :: gs)) := by
  have start : (emp : iProp σ) ⊢ₙ BasicUpdate.upd (someOf fun k : Region => Authority.own k ps) := by
    refine Complete.trans (Authority.fresh ([] : Permissions))
      (Complete.trans (BasicUpdate.mono ?_) BasicUpdate.trans)
    exact BI.exists_elim fun k =>
      Complete.trans (Authority.advance initial k)
        (BasicUpdate.mono (BI.exists_intro (Ψ := fun j => Authority.own (σ := σ) j ps) k))
  rw [ownedAccounts]
  exact Complete.trans BI.emp_sep.mpr
    (Complete.trans (BI.sep_mono_left start) BasicUpdate.frame_right)

/-- Each release must have its observation at the current heap. -/
theorem Observations.update {k s ps qs es finals}
    (checked : Observations k s ps es qs finals) :
    Authority.own (σ := σ) k ps ⊢ₙ BasicUpdate.upd (Authority.own k qs) := by
  induction checked with
  | nil => exact BasicUpdate.intro
  | cons step _ ih =>
    exact Complete.trans (Authority.advance step.trace k)
      (Complete.trans (BasicUpdate.mono ih) BasicUpdate.trans)

private theorem changeAccount {s ps qs es} {loans : Svr.Spec.Schedule} {gs : Accounts}
    (checked : ∀ k, ∃ finals, Observations k s ps es qs finals) :
    ownedAccounts σ (⟨loans,ps⟩ :: gs) ⊢ₙ BasicUpdate.upd (ownedAccounts σ (⟨loans,qs⟩ :: gs)) := by
  simp only [ownedAccounts]
  refine Complete.trans (BI.sep_mono_left (BI.exists_elim ?_)) BasicUpdate.frame_right
  intro k
  obtain ⟨_, observed⟩ := checked k
  exact Complete.trans observed.update
    (BasicUpdate.mono (BI.exists_intro (Ψ := fun j => Authority.own (σ := σ) j qs) k))

theorem Authorized.update {c d gs hs es} (a : Authorized c gs es d hs) :
    ownedAccounts σ gs ⊢ₙ BasicUpdate.upd (ownedAccounts σ hs) := by
  cases a with
  | localStep pt => exact changeAccount pt.releases
  | resume observed => exact changeAccount observed
  | push pt _ initial _ =>
    exact Complete.trans (changeAccount pt.releases)
      (Complete.trans (BasicUpdate.mono (acquireAccount initial _ _)) BasicUpdate.trans)
  | pop pt _ =>
    refine Complete.trans (changeAccount pt.releases) (BasicUpdate.mono ?_)
    rw [ownedAccounts]
    exact Complete.trans (BI.sep_mono_left BIAffine.drop) BI.emp_sep.mp

end Svr.Logic
