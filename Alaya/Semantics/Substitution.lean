import Alaya.Syntax.Substitution
import Alaya.Semantics.Denotation

/-! Renaming, substitution and β-contraction commute with denotation. -/

namespace Alaya
variable {s : Signature} {n : Nat} {Γ Δ : Ctx s n} {a b : Ty s.types n}
  (I : Interpretation s) (η : TyEnv n)

theorem denote_rename (t : Term s n Γ a) (r : Ren Γ Δ)
    (ρ : Env I η Γ) (δ : Env I η Δ) (h : ∀ {u} (v : Var Γ u), δ (r v) = ρ v) :
    denote I η δ (t.rename r) = denote I η ρ t := by
  induction t generalizing Δ with
  | var v => exact h v
  | const => rfl
  | app f x ihf ihx =>
    simp only [Term.rename, denote, ihf r ρ δ h, ihx r ρ δ h]
  | lam t ih =>
    funext x
    apply ih (Ren.up r) (Env.cons ρ x) (Env.cons δ x)
    intro u v
    cases v with
    | here => rfl
    | there v => exact h v

theorem denote_weaken (t : Term s n Γ a) (ρ : Env I η Γ) (x : b.interp I.types η) :
    denote I η (Env.cons ρ x) t.weaken = denote I η ρ t :=
  denote_rename I η t Var.there ρ (Env.cons ρ x) (fun _ => rfl)

theorem denote_subst (t : Term s n Γ a) (σ : Sub s Γ Δ)
    (ρ : Env I η Γ) (δ : Env I η Δ)
    (h : ∀ {u} (v : Var Γ u), denote I η δ (σ v) = ρ v) :
    denote I η δ (t.subst σ) = denote I η ρ t := by
  induction t generalizing Δ with
  | var v => exact h v
  | const => rfl
  | app f x ihf ihx =>
    simp only [Term.subst, denote, ihf σ ρ δ h, ihx σ ρ δ h]
  | lam t ih =>
    funext x
    apply ih (Sub.up σ) (Env.cons ρ x) (Env.cons δ x)
    intro u v
    cases v with
    | here => rfl
    | there v => exact (denote_weaken I η (σ v) δ x).trans (h v)

theorem denote_beta (body : Term s n (a :: Γ) b) (x : Term s n Γ a) (ρ : Env I η Γ) :
    denote I η ρ (body.beta x) = denote I η ρ (.app (.lam body) x) := by
  apply denote_subst I η body (Sub.single x) (Env.cons ρ (denote I η ρ x)) ρ
  intro u v
  cases v <;> rfl

end Alaya
