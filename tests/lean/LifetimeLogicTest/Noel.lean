import LifetimeLogic.Noel
import LifetimeLogicTest.Permissions

namespace LifetimeLogicTest.Ownership
open LifetimeLogic LifetimeLogicTest.Permissions Noel Ghost
open scoped Noel.Logic

variable {σ : Signature}
  [InG σ (Authority.Role LifetimeLogic.Permissions) (Authority.Resource LifetimeLogic.Permissions)]

-- Different generations cannot duplicate an allocation in the same frame.
theorem same_slot (n i j : Nat) :
    Authority.own (σ := σ) ⟨n,i⟩ [owner] ∗ₙ Authority.own ⟨n,j⟩ [field,owner]
      ⊢ₙ Connectives.pure False :=
  Authority.exclusive (σ := σ) (k := ⟨n,i⟩) (l := ⟨n,j⟩) rfl [owner] [field,owner]

-- The restored permission and observed value refer to the same execution.
-- The frame may include other allocations and unrelated ghost roles.
theorem restore (k : Region) (s : Nat → Int) (F : iProp σ) :
    Authority.own k [field,owner] ∗ₙ F ⊢ₙ BasicUpdate.upd
      ((Authority.own k [owner] ∧ₙ Connectives.pure
        (Observed k s [field,owner] [.release 0] [owner] [⟨k,0,⟨1,1⟩,[s 1]⟩])) ∗ₙ F) := by
  have ok : replay [field,owner] [.release 0] = .ok [owner] := rfl
  refine Complete.trans (Authority.replay_frame ok k s F) ?_
  refine BasicUpdate.mono (BI.sep_mono_left (BI.and_intro BI.and_elim_l ?_))
  refine Complete.trans BI.and_elim_r (BI.pure_mono ?_)
  rintro ⟨finals, observed⟩
  exact only_field observed ▸ observed

run_meta Alaya.Language.audit [``Authority.inhabit, ``Authority.exclusive, ``same_slot, ``restore,
  ``Borrow.reborrowAt, ``Borrow.finishNested, ``Borrow.refocus]

end LifetimeLogicTest.Ownership
