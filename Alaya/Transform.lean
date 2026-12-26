import Alaya.Check
import Alaya.MetaTheory
import Alaya.Normalization

/-! Partial renaming is useful when escaping a binder. β reduction is typed
throughout. Exhausting a budget returns a distinct, resumable result. -/
namespace Alaya

variable {s : Signature} {n : Nat} {Γ Δ : Ctx s n} {a b : Ty s.types n}

abbrev Projection {α : Type} (Γ Δ : List α) := ∀ {a}, Var Γ a → Option (Var Δ a)

def Projection.up {α : Type} {Γ Δ : List α} {b : α} (p : Projection Γ Δ) :
    Projection (b :: Γ) (b :: Δ)
  | _, .here => some .here
  | _, .there v => (p v).map Var.there

def Projection.drop {α : Type} {Γ : List α} {b : α} : Projection (b :: Γ) Γ
  | _, .here => none
  | _, .there v => some v

def Term.project {Γ Δ : Ctx s n} {a : Ty s.types n} (p : Projection Γ Δ) :
    Term s n Γ a → Option (Term s n Δ a)
  | .var v => (p v).map Term.var
  | .const c args => some (.const c args)
  | .app f x => do return .app (← f.project p) (← x.project p)
  | .lam t => do return .lam (← t.project (Projection.up p))

def Term.strengthen (t : Term s n (b :: Γ) a) : Option (Term s n Γ a) :=
  t.project Projection.drop

/-- One leftmost, outermost contraction, including under λ. -/
def Term.step {Γ : Ctx s n} {a : Ty s.types n} :
    Term s n Γ a → Option (Term s n Γ a)
  | .var _ | .const .. => none
  | .lam t => t.step.map Term.lam
  | .app (.lam body) x => some (body.beta x)
  | .app f x =>
    match f.step with
    | some f' => some (.app f' x)
    | none => x.step.map (Term.app f)

inductive Reduction (s : Signature) (n : Nat) (Γ : Ctx s n) (a : Ty s.types n) where
  | normal (term : Term s n Γ a)
  | exhausted (residual : Term s n Γ a)

def Term.normalize (t : Term s n Γ a) (fuel : Nat) : Reduction s n Γ a :=
  match t.step with
  | none => .normal t
  | some next =>
    match fuel with
    | 0 => .exhausted t
    | k + 1 => next.normalize k
termination_by fuel

def Reduction.term : Reduction s n Γ a → Term s n Γ a
  | .normal t | .exhausted t => t

private theorem project_rename_cancel {s : Signature} {n : Nat} {Γ Δ : Ctx s n}
    {a : Ty s.types n} (x : Term s n Γ a) (r : Ren Γ Δ) (p : Projection Δ Γ)
    (h : ∀ {u} (v : Var Γ u), p (r v) = some v) :
    (x.rename r).project p = some x := by
  induction x generalizing Δ with
  | var v =>
    change Option.map Term.var (p (r v)) = some (Term.var v)
    rw [h v]
    rfl
  | const => rfl
  | app f y ihf ihy =>
    simp only [Term.rename, Term.project]
    rw [ihf r p h, ihy r p h]
    rfl
  | lam body ih =>
    rename_i dom ctx result
    simp only [Term.rename, Term.project]
    have h' : ∀ {u} (v : Var (dom :: ctx) u),
        Projection.up (b := dom) p (Ren.up r v) = some v := by
      intro u v
      cases v with
      | here => rfl
      | there v =>
        change Option.map Var.there (p (r v)) = some (Var.there v)
        rw [h v]
        rfl
    rw [ih (Ren.up r) (Projection.up p) h']
    rfl

theorem strengthen_weaken (x : Term s n Γ a) :
    (x.weaken (b := b)).strengthen = some x := by
  exact project_rename_cancel x Var.there Projection.drop (fun _ => rfl)

private theorem project_section_exact {s : Signature} {n : Nat} {Γ Δ : Ctx s n}
    {a : Ty s.types n} (x : Term s n Γ a) (p : Projection Γ Δ) (r : Ren Δ Γ)
    (h : ∀ {u} (v : Var Γ u) (w : Var Δ u), p v = some w → r w = v) :
    ∀ y, x.project p = some y → y.rename r = x := by
  induction x generalizing Δ with
  | var v =>
    intro y hy
    simp only [Term.project] at hy
    cases hv : p v with
    | none => rw [hv] at hy; simp at hy
    | some w =>
      rw [hv] at hy
      simp only [Option.map_some, Option.some.injEq] at hy
      subst y
      change Term.var (r w) = Term.var v
      exact congrArg Term.var (h v w hv)
  | const c args =>
    intro y hy
    simp only [Term.project, Option.some.injEq] at hy
    subst y
    rfl
  | app f y ihf ihy =>
    intro z hz
    simp only [Term.project] at hz
    cases hf : f.project p with
    | none => rw [hf] at hz; simp at hz
    | some f' =>
      cases hy : y.project p with
      | none => rw [hf, hy] at hz; simp at hz
      | some y' =>
        rw [hf, hy] at hz
        simp only [bind, Option.bind, pure, Option.some.injEq] at hz
        subst z
        change Term.app (f'.rename r) (y'.rename r) = Term.app f y
        rw [ihf p r h f' hf, ihy p r h y' hy]
  | lam body ih =>
    rename_i dom ctx cod
    intro z hz
    simp only [Term.project] at hz
    cases hb : body.project (Projection.up (b := dom) p) with
    | none => rw [hb] at hz; simp at hz
    | some boy =>
      rw [hb] at hz
      simp only [bind, Option.bind, pure, Option.some.injEq] at hz
      subst z
      change Term.lam (boy.rename (Ren.up r)) = Term.lam body
      apply congrArg Term.lam
      apply ih (Projection.up (b := dom) p) (Ren.up r)
      · intro u v w hw
        cases v with
        | here =>
          simp only [Projection.up, Option.some.injEq] at hw
          subst w
          rfl
        | there v =>
          cases hv : p v with
          | none => simp [Projection.up, hv] at hw
          | some wv =>
            simp only [Projection.up, hv, Option.map_some, Option.some.injEq] at hw
            subst w
            change Var.there (r wv) = Var.there v
            exact congrArg Var.there (h v wv hv)
      · exact hb

theorem strengthen_exact (x : Term s n (b :: Γ) a) (y : Term s n Γ a)
    (h : x.strengthen = some y) : y.weaken = x := by
  have hsec : ∀ {u} (v : Var (b :: Γ) u) (w : Var Γ u),
      Projection.drop v = some w → Var.there w = v := by
    intro u v w hv
    cases v with
    | here => simp [Projection.drop] at hv
    | there v =>
      simp only [Projection.drop, Option.some.injEq] at hv
      subst w
      rfl
  exact project_section_exact x Projection.drop Var.there hsec y h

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

theorem normalization (x : Term s n Γ a) :
    ∃ k y, x.normalize k = .normal y := by
  exact normalizes_of_sn (SN.of_term x)

end Alaya
