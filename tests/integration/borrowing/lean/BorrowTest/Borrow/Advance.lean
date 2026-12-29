import BorrowTest.Borrow.Pointer

/-! The allowed state changes of a spatial proof program. In particular,
the resource algebra's frame-preserving update alone cannot activate
a suspended reference, revive a loan or skip a release. -/
namespace BorrowTest.Borrow

inductive Advances (s : State) : State → Prop where
  | now : Advances s s
  | project {t u} (prior : Advances s t) (i : Side) (ok : borrowField t i = .ok u) : Advances s u
  | action {t u} (prior : Advances s t) (γ : Name) (a : Action)
      (ok : step t γ a = .ok u) : Advances s u

namespace Advances
variable {s t u : State}

theorem trans (a : Advances s t) (b : Advances t u) : Advances s u := by
  induction b with
  | now => exact a
  | project _ i ok ih => exact .project ih i ok
  | action _ γ act ok ih => exact .action ih γ act ok

theorem step_shape {γ : Name} {a : Action} (ok : step s γ a = .ok t) :
    s.region = t.region ∧ t.phase ≠ .parent := by
  unfold step at ok
  cases h : s.phase with
  | parent | sealed => simp [h] at ok
  | field i stack =>
    simp only [h] at ok
    split at ok
    · cases a with
      | write z =>
        simp only [act] at ok
        split at ok
        · cases ok; exact ⟨rfl, by simp [h]⟩
        · contradiction
      | reborrow => cases ok; exact ⟨rfl, by simp⟩
      | release => cases ok; cases stack <;> exact ⟨rfl, by simp⟩
    · contradiction

theorem region (a : Advances s t) : s.region = t.region := by
  induction a with
  | now => rfl
  | action _ _ _ ok ih => exact ih.trans (step_shape ok).1
  | project _ _ ok ih =>
    unfold borrowField at ok
    split at ok
    · cases ok; exact ih
    · contradiction

/-- Once the initial projection has occurred, precisely the original
stack protocol is available. No additional loan may be manufactured. -/
theorem after_projection (a : Advances s t) (start : s.phase ≠ .parent) :
    Future s t ∧ t.phase ≠ .parent := by
  induction a with
  | now => exact ⟨.now, start⟩
  | action _ γ act ok ih => exact ⟨.later ih.1 γ act ok, (step_shape ok).2⟩
  | project _ _ ok ih => simp [borrowField, ih.2] at ok

theorem stable (a : Advances s t) (done : s.phase = .sealed) : t = s :=
  sealed_stable done (a.after_projection (by simp [done])).1

theorem preserves {k p i} (a : Advances s t) (h : Tracks k p i s) : Tracks k p i t := by
  have live : s.phase ≠ .parent := by
    intro eq
    have life := h.lifecycle
    simp [Lifecycle, eq] at life
  exact h.future (a.after_projection live).1

end Advances

run_meta Alaya.Language.audit [``Advances.trans, ``Advances.region, ``Advances.after_projection,
  ``Advances.stable, ``Advances.preserves]

end BorrowTest.Borrow
