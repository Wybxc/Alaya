import Alaya.Syntax.Term
import Alaya.Semantics.Interpretation

/-! The meaning of terms under an interpretation and a variable assignment. -/

namespace Alaya

variable {s : Signature} {n : Nat} {Γ Δ Ξ : Ctx s n} {a b : Ty s.types n}

/-- Assign a Lean value of the appropriate type to each variable in the context. -/
abbrev Env (I : Interpretation s) (η : TyEnv n) (Γ : Ctx s n) :=
  ∀ {a}, Var Γ a → a.interp I.types η

def Env.empty {I : Interpretation s} {η : TyEnv n} : Env I η [] :=
  fun {_} v => nomatch v

def Env.cons {I : Interpretation s} {η : TyEnv n} (ρ : Env I η Γ)
    (x : a.interp I.types η) : Env I η (a :: Γ)
  | _, .here => x
  | _, .there v => ρ v

/-- Interpret a term by looking up variables and constants and using Lean functions for lambdas. -/
def denote {Γ : Ctx s n} {a : Ty s.types n} (I : Interpretation s) (η : TyEnv n) (ρ : Env I η Γ) :
    Term s n Γ a → a.interp I.types η
  | .var v => ρ v
  | .const c args =>
    cast (Ty.interp_inst I.types η args c.val.scheme.body).symm
      (I.value c (fun i => (args i).interp I.types η))
  | .app f x => denote I η ρ f (denote I η ρ x)
  | .lam t => fun x => denote I η (Env.cons ρ x) t

/-- Interpret a term with no type parameters or free variables. -/
def closed {a : Ty s.types 0} (I : Interpretation s) (t : Term s 0 [] a) : a.interp I.types Fin.elim0 :=
  denote I Fin.elim0 Env.empty t

end Alaya
