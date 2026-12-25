import Alaya.Types

/-! Intrinsically scoped terms, parallel substitutions and their semantics.
Context index zero always denotes the innermost binder. -/
namespace Alaya

inductive Var {α : Type} : List α → α → Type
  | here : Var (a :: Γ) a
  | there : Var Γ a → Var (b :: Γ) a

def Var.index {α : Type} {Γ : List α} {a : α} : Var Γ a → Nat
  | .here => 0
  | .there i => i.index + 1

abbrev Ctx (s : Signature) (n : Nat) := List (Ty s.types n)

inductive Term (s : Signature) (n : Nat) : Ctx s n → Ty s.types n → Type
  | var : Var Γ a → Term s n Γ a
  | const (c : ConstKey s) (args : Fin c.val.scheme.params → Ty s.types n) :
      Term s n Γ (c.val.scheme.body.inst args)
  | app : Term s n Γ (.arr a b) → Term s n Γ a → Term s n Γ b
  | lam : Term s n (a :: Γ) b → Term s n Γ (.arr a b)

variable {s : Signature} {n : Nat} {Γ Δ Ξ : Ctx s n} {a b : Ty s.types n}

abbrev Ren {α : Type} (Γ Δ : List α) := ∀ {a}, Var Γ a → Var Δ a
abbrev Sub (s : Signature) {n : Nat} (Γ Δ : Ctx s n) := ∀ {a}, Var Γ a → Term s n Δ a

def Ren.up {α : Type} {Γ Δ : List α} {b : α} (r : Ren Γ Δ) : Ren (b :: Γ) (b :: Δ)
  | _, .here => .here
  | _, .there v => .there (r v)

def Term.rename {Γ Δ : Ctx s n} {a : Ty s.types n} (r : Ren Γ Δ) : Term s n Γ a → Term s n Δ a
  | .var v => .var (r v)
  | .const c args => .const c args
  | .app f x => .app (f.rename r) (x.rename r)
  | .lam t => .lam (t.rename (Ren.up r))

def Term.weaken (t : Term s n Γ a) : Term s n (b :: Γ) a := t.rename Var.there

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

def Term.beta (body : Term s n (a :: Γ) b) (x : Term s n Γ a) : Term s n Γ b :=
  body.subst (Sub.single x)

/-- Surface let is non-recursive. -/
def Term.letE (x : Term s n Γ a) (body : Term s n (a :: Γ) b) : Term s n Γ b :=
  .app (.lam body) x

abbrev Env (I : Interpretation s) (η : TyEnv n) (Γ : Ctx s n) :=
  ∀ {a}, Var Γ a → a.interp I.types η

def Env.empty {I : Interpretation s} {η : TyEnv n} : Env I η [] :=
  fun {_} v => nomatch v

def Env.cons {I : Interpretation s} {η : TyEnv n} (ρ : Env I η Γ)
    (x : a.interp I.types η) : Env I η (a :: Γ)
  | _, .here => x
  | _, .there v => ρ v

def denote {Γ : Ctx s n} {a : Ty s.types n} (I : Interpretation s) (η : TyEnv n) (ρ : Env I η Γ) :
    Term s n Γ a → a.interp I.types η
  | .var v => ρ v
  | .const c args =>
    cast (Ty.interp_inst I.types η args c.val.scheme.body).symm
      (I.value c (fun i => (args i).interp I.types η))
  | .app f x => denote I η ρ f (denote I η ρ x)
  | .lam t => fun x => denote I η (Env.cons ρ x) t

def closed {a : Ty s.types 0} (I : Interpretation s) (t : Term s 0 [] a) : a.interp I.types Fin.elim0 :=
  denote I Fin.elim0 Env.empty t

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

theorem subst_compose {Ξ : Ctx s n} (x : Term s n Γ a)
    (f : Sub s Γ Δ) (g : Sub s Δ Ξ) :
    (x.subst f).subst g = x.subst (fun v => (f v).subst g) := by
  sorry

end Alaya
