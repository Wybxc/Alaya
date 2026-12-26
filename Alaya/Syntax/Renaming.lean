import Alaya.Syntax.Term

/-! Type-preserving changes of variable context. -/

namespace Alaya

variable {s : Signature} {n : Nat} {Γ Δ Ξ : Ctx s n} {a b : Ty s.types n}

abbrev Ren {α : Type} (Γ Δ : List α) := ∀ {a}, Var Γ a → Var Δ a

def Ren.up {α : Type} {Γ Δ : List α} {b : α} (r : Ren Γ Δ) : Ren (b :: Γ) (b :: Δ)
  | _, .here => .here
  | _, .there v => .there (r v)

def Term.rename {Γ Δ : Ctx s n} {a : Ty s.types n} (r : Ren Γ Δ) : Term s n Γ a → Term s n Δ a
  | .var v => .var (r v)
  | .const c args => .const c args
  | .app f x => .app (f.rename r) (x.rename r)
  | .lam t => .lam (t.rename (Ren.up r))

def Term.weaken (t : Term s n Γ a) : Term s n (b :: Γ) a := t.rename Var.there

theorem Ren.up_id {α : Type} (A : List α) (b : α) :
    @Ren.up α A A b (fun {a : α} (v : Var A a) => v) =
      (fun {a : α} (v : Var (b :: A) a) => v) := by
  funext a v
  cases v <;> rfl

theorem rename_id (x : Term s n Γ a) : x.rename (fun v => v) = x := by
  induction x with
  | var _ => rfl
  | const _ _ => rfl
  | app h y ihh ihy =>
    simp only [Term.rename]
    rw [ihh, ihy]
  | lam _ ih =>
    simp only [Term.rename]
    change Term.lam (Term.rename (Ren.up (fun v => v)) _) = Term.lam _
    rw [Ren.up_id]
    exact congrArg Term.lam ih

theorem rename_comp {s : Signature} {n : Nat} {Γ Δ Ξ : Ctx s n} {a : Ty s.types n}
    (x : Term s n Γ a) (r : Ren Γ Δ) (q : Ren Δ Ξ) :
    (x.rename r).rename q = x.rename (fun v => q (r v)) := by
  induction x generalizing Δ Ξ with
  | var v => rfl
  | const => rfl
  | app f y ihf ihy => simp only [Term.rename, ihf, ihy]
  | lam body ih =>
    simp only [Term.rename]
    apply congrArg Term.lam
    refine (ih (Ren.up r) (Ren.up q)).trans ?_
    congr 1
    funext u v
    cases v <;> rfl

theorem weaken_rename_up {s : Signature} {n : Nat} {Γ Δ : Ctx s n}
    {b : Ty s.types n} {a : Ty s.types n}
    (x : Term s n Γ a) (q : Ren Γ Δ) :
    (x.weaken (b := b)).rename (Ren.up q) = (x.rename q).weaken (b := b) := by
  unfold Term.weaken
  calc
    (x.rename Var.there).rename (Ren.up q) = x.rename (fun v => Ren.up q (Var.there v)) :=
      rename_comp x Var.there (Ren.up q)
    _ = x.rename (fun v => Var.there (q v)) := by
      congr 1
    _ = (x.rename q).rename Var.there := (rename_comp x q Var.there).symm

end Alaya
