import Alaya.Transform.Reduction
import Alaya.Transform.Normalization
import Alaya.Semantics.Substitution

/-! Semantic preservation and termination of the executable reduction strategy. -/

namespace Alaya

variable {s : Signature} {n : Nat} {Γ Δ : Ctx s n} {a b : Ty s.types n}

theorem step_sound {s : Signature} {n : Nat} {Γ : Ctx s n} {a : Ty s.types n}
    (I : Interpretation s) (η : TyEnv n) (ρ : Env I η Γ)
    (x y : Term s n Γ a) (step : x.step = some y) :
    denote I η ρ y = denote I η ρ x := by
  induction x with
  | var v => simp [Term.step] at step
  | const c args => simp [Term.step] at step
  | lam body ih =>
    rw [Term.step.eq_3] at step
    cases hb : body.step with
    | none => rw [hb] at step; cases step
    | some body' =>
      rw [hb] at step
      simp only [Option.map_some, Option.some.injEq] at step
      subst y
      funext v
      simp only [denote]
      exact ih (Env.cons ρ v) body' hb
  | app f arg ihf iharg =>
    rename_i dom cod
    by_cases hlam : ∃ body, f = Term.lam body
    · obtain ⟨body, rfl⟩ := hlam
      rw [Term.step.eq_4] at step
      simp only [Option.some.injEq] at step
      subst y
      exact denote_beta I η body arg ρ
    · have hne : ∀ body, f ≠ Term.lam body := by
        intro body h
        exact hlam ⟨body, h⟩
      rw [Term.step.eq_5 dom arg f hne] at step
      cases hf : f.step with
      | none =>
        rw [hf] at step
        cases ha : arg.step with
        | none => rw [ha] at step; cases step
        | some arg' =>
          rw [ha] at step
          simp only [Option.map_some, Option.some.injEq] at step
          subst y
          simp only [denote]
          rw [iharg ρ arg' ha]
      | some f' =>
        rw [hf] at step
        simp only [Option.some.injEq] at step
        subst y
        simp only [denote]
        rw [ihf ρ f' hf]

/-- Even a partially reduced term has the same denotation as the input. -/
theorem normalize_sound (I : Interpretation s) (η : TyEnv n) (ρ : Env I η Γ)
    (x : Term s n Γ a) (fuel : Nat) :
    denote I η ρ (x.normalize fuel).term = denote I η ρ x := by
  induction fuel generalizing x with
  | zero =>
    rw [Term.normalize]
    cases x.step <;> rfl
  | succ k ih =>
    rw [Term.normalize]
    cases hx : x.step with
    | none => rfl
    | some y => exact (ih y).trans (step_sound I η ρ x y hx)

theorem normal_stuck_aux {s : Signature} {n : Nat} {Γ : Ctx s n} {a : Ty s.types n}
    (fuel : Nat) : ∀ (x y : Term s n Γ a),
      x.normalize fuel = .normal y → y.step = none := by
  induction fuel with
  | zero =>
    intro x y h
    rw [Term.normalize] at h
    split at h
    · cases h; assumption
    · cases h
  | succ k ih =>
    intro x y h
    rw [Term.normalize] at h
    split at h
    · cases h; assumption
    · rename_i next _
      exact ih next y h

theorem normal_stuck (x y : Term s n Γ a) (fuel : Nat)
    (h : x.normalize fuel = .normal y) : y.step = none := by
  exact normal_stuck_aux fuel x y h

theorem step_to_beta {x y : Term s n Γ a} (h : x.step = some y) : BetaStep x y := by
  induction x with
  | var v => simp [Term.step] at h
  | const c args => simp [Term.step] at h
  | lam body ih =>
      rw [Term.step.eq_3] at h
      cases hb : body.step with
      | none => rw [hb] at h; cases h
      | some body' =>
          rw [hb] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst y
          exact BetaStep.lam (ih hb)
  | app f arg ihf iharg =>
      rename_i dom cod
      by_cases hlam : ∃ body, f = Term.lam body
      · obtain ⟨body, rfl⟩ := hlam
        rw [Term.step.eq_4] at h
        simp only [Option.some.injEq] at h
        subst y
        exact BetaStep.beta (Term.lam body) body arg rfl
      · have hne : ∀ body, f ≠ Term.lam body := by
          intro body hf
          exact hlam ⟨body, hf⟩
        rw [Term.step.eq_5 dom arg f hne] at h
        cases hf : f.step with
        | none =>
            rw [hf] at h
            cases ha : arg.step with
            | none => rw [ha] at h; cases h
            | some arg' =>
                rw [ha] at h
                simp only [Option.map_some, Option.some.injEq] at h
                subst y
                exact BetaStep.appR (iharg ha)
        | some f' =>
            rw [hf] at h
            simp only [Option.some.injEq] at h
            subst y
            exact BetaStep.appL (ihf hf)

private theorem normalizes_of_sn {x : Term s n Γ a} (hx : SN x) :
    ∃ k y, x.normalize k = .normal y := by
  induction hx with
  | intro x hacc ih =>
      cases hstep : x.step with
      | none =>
          refine ⟨0, x, ?_⟩
          rw [Term.normalize, hstep]
      | some y =>
          have hy : BetaStep x y := step_to_beta hstep
          obtain ⟨k, z, hk⟩ := ih y hy
          refine ⟨k + 1, z, ?_⟩
          rw [Term.normalize, hstep]
          exact hk

/-- Every typed term reaches a normal form with some finite budget. -/
theorem normalization (x : Term s n Γ a) :
    ∃ k y, x.normalize k = .normal y := by
  exact normalizes_of_sn (SN.of_term x)

end Alaya
