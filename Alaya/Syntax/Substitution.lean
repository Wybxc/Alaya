import Alaya.Syntax.Renaming

/-! Capture-avoiding parallel substitution and its composition laws. -/

namespace Alaya

variable {s : Signature} {n : Nat} {Γ Δ Ξ : Ctx s n} {a b : Ty s.types n}

abbrev Sub (s : Signature) {n : Nat} (Γ Δ : Ctx s n) := ∀ {a}, Var Γ a → Term s n Δ a

/-- Extend a substitution under a fresh binder. -/
def Sub.up (σ : Sub s Γ Δ) : Sub s (b :: Γ) (b :: Δ)
  | _, .here => .var .here
  | _, .there v => (σ v).weaken

def Term.subst {Γ Δ : Ctx s n} {a : Ty s.types n} (σ : Sub s Γ Δ) : Term s n Γ a → Term s n Δ a
  | .var v => σ v
  | .const c args => .const c args
  | .app f x => .app (f.subst σ) (x.subst σ)
  | .lam t => .lam (t.subst (Sub.up σ))

def Sub.single (x : Term s n Γ a) : Sub s (a :: Γ) Γ
  | _, .here => x
  | _, .there v => .var v

/-- Substitute the argument for the innermost variable of the body. -/
def Term.beta (body : Term s n (a :: Γ) b) (x : Term s n Γ a) : Term s n Γ b :=
  body.subst (Sub.single x)

theorem rename_subst {s : Signature} {n : Nat} {Γ Δ Ξ : Ctx s n} {a : Ty s.types n}
    (x : Term s n Γ a) (σ : Sub s Γ Δ) (q : Ren Δ Ξ) :
    (x.subst σ).rename q = x.subst (fun v => (σ v).rename q) := by
  induction x generalizing Δ Ξ with
  | var v => rfl
  | const => rfl
  | app f y ihf ihy => simp only [Term.subst, Term.rename, ihf, ihy]
  | lam body ih =>
    simp only [Term.subst, Term.rename]
    apply congrArg Term.lam
    rw [ih]
    congr 1
    funext u v
    cases v with
    | here => rfl
    | there v =>
      rename_i dom cod
      simp only [Sub.up]
      exact weaken_rename_up (σ v) q

theorem subst_rename {s : Signature} {n : Nat} {Γ Δ Ξ : Ctx s n} {a : Ty s.types n}
    (x : Term s n Γ a) (r : Ren Γ Δ) (σ : Sub s Δ Ξ) :
    (x.rename r).subst σ = x.subst (fun v => σ (r v)) := by
  induction x generalizing Δ Ξ with
  | var v => rfl
  | const => rfl
  | app f y ihf ihy => simp only [Term.rename, Term.subst, ihf, ihy]
  | lam body ih =>
    simp only [Term.rename, Term.subst]
    apply congrArg Term.lam
    rw [ih]
    congr 1
    funext u v
    cases v with
    | here => rfl
    | there v => rfl

theorem weaken_subst1 {s : Signature} {n : Nat} {Γ Δ : Ctx s n} {a : Ty s.types n}
    (x : Term s n Γ a) (σ : Sub s Γ Δ) (c : Ty s.types n) :
    (x.subst σ).weaken (b := c) = (x.weaken (b := c)).subst (Sub.up (b := c) σ) := by
  unfold Term.weaken
  calc
    (x.subst σ).rename Var.there = x.subst (fun v => (σ v).rename Var.there) :=
      rename_subst x σ Var.there
    _ = (x.rename Var.there).subst (Sub.up (b := c) σ) :=
      (subst_rename x Var.there (Sub.up (b := c) σ)).symm

theorem subst_up_comp {s : Signature} {n : Nat} {Γ Δ Ξ : Ctx s n}
    {bt : Ty s.types n} (f : Sub s Γ Δ) (g : Sub s Δ Ξ) :
    ∀ {a : Ty s.types n} (v : Var (bt :: Γ) a),
      Sub.up (fun v => (f v).subst g) v = (Sub.up f v).subst (Sub.up g) := by
  intro a v
  cases v with
  | here => rfl
  | there v =>
    simp only [Sub.up]
    exact weaken_subst1 (f v) g bt

theorem subst_compose {Ξ : Ctx s n} (x : Term s n Γ a)
    (f : Sub s Γ Δ) (g : Sub s Δ Ξ) :
    (x.subst f).subst g = x.subst (fun v => (f v).subst g) := by
  induction x generalizing Δ Ξ with
  | var v => rfl
  | const => rfl
  | app h y ihh ihy => simp only [Term.subst, ihh, ihy]
  | lam body ih =>
    simp only [Term.subst]
    rw [ih (Sub.up f) (Sub.up g)]
    apply congrArg Term.lam
    congr 1
    symm
    funext ty v
    exact subst_up_comp f g v

end Alaya
