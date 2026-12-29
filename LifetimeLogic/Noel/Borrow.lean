import Noel.Core.BI

/-! An exclusive borrow exposes an arbitrary assertion and keeps the
restoration proof separate. Ending the borrow consumes the permission
required by its lender. The closing assertion can depend on the final
value, including an abstract or recursively defined value. -/
namespace LifetimeLogic.Borrow
open Noel Connectives
open scoped Noel.Logic

variable {A V : Type} [BI A] {ticket R S : A} {P Q U : V → A} {x : V}

def restore (ticket : A) (P Q : V → A) :=
  all fun y => ticket ∗ₙ P y -∗ₙ Q y

def during (ticket : A) (P Q : V → A) (x : V) :=
  P x ∗ₙ restore ticket P Q

theorem lend (split : R ⊢ₙ P x ∗ₙ S)
    (close : ∀ y, S ∗ₙ (ticket ∗ₙ P y) ⊢ₙ Q y) :
    R ⊢ₙ during ticket P Q x :=
  Complete.trans split (BI.sep_mono_right (BI.forall_intro fun y => BI.wand_intro (close y)))

theorem finish :
    ticket ∗ₙ during ticket P Q x ⊢ₙ Q x :=
  Complete.trans BI.sep_assoc.mpr
    (Complete.trans BI.sep_symm (BI.wand_elim (BI.forall_elim x)))

theorem release : during emp P Q x ⊢ₙ Q x :=
  Complete.trans BI.emp_sep.mpr finish

/-- A child first restores its parent. The parent's continuation remains
available to lend it again or to finish the original borrow. -/
theorem reborrow (child : A) (focus : P x ⊢ₙ during child U P x) :
    during ticket P Q x ⊢ₙ during child U (during ticket P Q) x := by
  refine Complete.trans (BI.sep_mono_left focus) ?_
  unfold during
  refine Complete.trans BI.sep_assoc.mp (BI.sep_mono_right ?_)
  refine BI.forall_intro fun y => BI.wand_intro ?_
  refine Complete.trans BI.sep_symm (Complete.trans BI.sep_assoc.mpr ?_)
  exact BI.sep_mono_left (Complete.trans BI.sep_symm (BI.wand_elim (BI.forall_elim y)))

end LifetimeLogic.Borrow
