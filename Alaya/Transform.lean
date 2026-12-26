import Alaya.Check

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

theorem strengthen_exact (x : Term s n (b :: Γ) a) (y : Term s n Γ a)
    (h : x.strengthen = some y) : y.weaken = x := by
  sorry

theorem step_sound (I : Interpretation s) (η : TyEnv n) (ρ : Env I η Γ)
    (x y : Term s n Γ a) (step : x.step = some y) :
    denote I η ρ y = denote I η ρ x := by
  sorry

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

theorem normalization (x : Term s n Γ a) :
    ∃ k y, x.normalize k = .normal y := by
  sorry

end Alaya
