import Alaya.Typing.Resolve
import Alaya.Syntax.Term

/-! Recover a typed term from raw syntax. -/

namespace Alaya

def lookupVar {α : Type} (Γ : List α) (i : Nat) : Option (Σ a, Var Γ a) :=
  match Γ, i with
  | [], _ => none
  | a :: _, 0 => some ⟨a, .here⟩
  | _ :: Δ, j+1 => (lookupVar Δ j).map fun ⟨a, v⟩ => ⟨a, .there v⟩

abbrev Inferred (s : Signature) (n : Nat) (Γ : Ctx s n) := Σ a, Term s n Γ a

/-- Both lookup functions return keys with proofs of membership in this signature. -/
structure Resolver (s : Signature) where
  types : TypeLookup s.types
  consts : Id → Option (ConstKey s)

def Resolver.linear (s : Signature) : Resolver s :=
  ⟨TypeLookup.linear s.types, fun id => resolve Decl.id id s.consts⟩

/-- Infer a type and construct the corresponding term. Use `check` to retain input equality. -/
def Resolver.infer {s : Signature} (r : Resolver s) (n : Nat) (Γ : Ctx s n) : Raw → Result (Inferred s n Γ)
  | .var i => do
    let some ⟨a, v⟩ := lookupVar Γ i | throw (.unbound i)
    return ⟨a, .var v⟩
  | .const id args => do
    let some c := r.consts id | throw (.unknownConst id)
    let ts ← args.mapM (RawTy.checkUsing r.types n)
    let θ ← vectorOfList id c.val.scheme.params ts
    return ⟨_, .const c θ⟩
  | .app f x => do
    let ⟨t, f'⟩ ← r.infer n Γ f
    match t, f' with
    | .arr a b, fn =>
      let ⟨u, arg⟩ ← r.infer n Γ x
      if h : u = a then return ⟨b, .app fn (h ▸ arg)⟩
      else throw (.mismatch a.erase u.erase)
    | other, _ => throw (.notFunction other.erase)
  | .lam dom body => do
    let a ← dom.checkUsing r.types n
    let ⟨b, t⟩ ← r.infer n (a :: Γ) body
    return ⟨.arr a b, .lam t⟩

def infer (s : Signature) (n : Nat) (Γ : Ctx s n) (t : Raw) : Result (Inferred s n Γ) :=
  (Resolver.linear s).infer n Γ t

/-- A term whose erasure is exactly the supplied input, together with its inferred type. -/
structure Checked (s : Signature) (n : Nat) (Γ : Ctx s n) (input : Raw) where
  ty : Ty s.types n
  term : Term s n Γ ty
  faithful : term.erase = input

/-- Check an input with `n` type parameters and free variables from `Γ`. -/
def Resolver.check {s : Signature} (r : Resolver s) (n : Nat) (Γ : Ctx s n) (input : Raw) :
    Result (Checked s n Γ input) := do
  let ⟨ty, term⟩ ← r.infer n Γ input
  if h : term.erase = input then return ⟨ty, term, h⟩
  else throw .roundTrip

/-- Require a particular result type and retain a proof of exact erasure. -/
def Resolver.checkAs {s : Signature} (r : Resolver s) (n : Nat) (Γ : Ctx s n) (input : Raw) (ty : Ty s.types n) :
    Result {t : Term s n Γ ty // t.erase = input} := do
  let ⟨a, t, h⟩ ← r.check n Γ input
  if e : a = ty then
    return e ▸ (⟨t, h⟩ : {u : Term s n Γ a // u.erase = input})
  else throw (.mismatch ty.erase a.erase)

def check (s : Signature) (n : Nat) (Γ : Ctx s n) (input : Raw) :
    Result (Checked s n Γ input) :=
  (Resolver.linear s).check n Γ input

def checkAs (s : Signature) (n : Nat) (Γ : Ctx s n) (input : Raw) (ty : Ty s.types n) :
    Result {t : Term s n Γ ty // t.erase = input} :=
  (Resolver.linear s).checkAs n Γ input ty

/-- Check a closed input and return its type as raw syntax. -/
def typeOf (s : Signature) (input : Raw) : Result RawTy := do
  return (← check s 0 [] input).ty.erase

/-- Extract only on evidence of a successful check. No fallback term or panic. -/
def readTerm (s : Signature) (n : Nat) (Γ : Ctx s n) (raw : Raw) (a : Ty s.types n)
    (ok : (checkAs s n Γ raw a).toOption.isSome = true := by rfl) : Term s n Γ a :=
  ((checkAs s n Γ raw a).toOption.get ok).val

theorem erase_readTerm (s : Signature) (n : Nat) (Γ : Ctx s n) (raw : Raw) (a : Ty s.types n)
    (ok : (checkAs s n Γ raw a).toOption.isSome = true) :
    (readTerm s n Γ raw a ok).erase = raw :=
  ((checkAs s n Γ raw a).toOption.get ok).property

end Alaya
