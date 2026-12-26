import Alaya.Syntax.Signature

/-! Well-scoped and well-typed terms. Contexts list the most recent binder first. -/

namespace Alaya

/-- A position in a context, indexed by the type at that position. -/
inductive Var {α : Type} : List α → α → Type
  | here : Var (a :: Γ) a
  | there : Var Γ a → Var (b :: Γ) a

def Var.index {α : Type} {Γ : List α} {a : α} : Var Γ a → Nat
  | .here => 0
  | .there i => i.index + 1

abbrev Ctx (s : Signature) (n : Nat) := List (Ty s.types n)

/-- A term in signature `s` indexed by its type parameters, variable context and result type. -/
inductive Term (s : Signature) (n : Nat) : Ctx s n → Ty s.types n → Type
  | var : Var Γ a → Term s n Γ a
  | const (c : ConstKey s) (args : Fin c.val.scheme.params → Ty s.types n) :
      Term s n Γ (c.val.scheme.body.inst args)
  | app : Term s n Γ (.arr a b) → Term s n Γ a → Term s n Γ b
  | lam : Term s n (a :: Γ) b → Term s n Γ (.arr a b)

variable {s : Signature} {n : Nat} {Γ Δ Ξ : Ctx s n} {a b : Ty s.types n}

/-- Surface let is non-recursive. -/
def Term.letE (x : Term s n Γ a) (body : Term s n (a :: Γ) b) : Term s n Γ b :=
  .app (.lam body) x

/-- Recover the raw input, retaining binder types and all explicit type arguments. -/
def Term.erase {Γ : Ctx s n} {a : Ty s.types n} : Term s n Γ a → Raw
  | .var v => .var v.index
  | .const c args => .const c.val.id (List.ofFn fun i => (args i).erase)
  | .app f x => .app f.erase x.erase
  | .lam (a := dom) body => .lam dom.erase body.erase

end Alaya
