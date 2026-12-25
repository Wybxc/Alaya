import Alaya.Term

/-! Untrusted syntax → checked syntax. The public result carries its round-trip law. -/
namespace Alaya

mutual
inductive RawTy where
  | param (index : Nat)
  | ctor (id : Id) (args : RawArgs)
  | prop
  | arr (dom cod : RawTy)
  deriving Repr, DecidableEq, BEq
inductive RawArgs where
  | nil
  | cons (head : RawTy) (tail : RawArgs)
  deriving Repr, DecidableEq, BEq
end

def RawTy.con (id : Id) (args : List RawTy := []) : RawTy :=
  .ctor id (args.foldr RawArgs.cons .nil)

def RawArgs.list : RawArgs → List RawTy
  | .nil => []
  | .cons a as => a :: as.list

inductive Raw where
  | var (index : Nat)
  | const (id : Id) (args : List RawTy := [])
  | app (fn arg : Raw)
  | lam (dom : RawTy) (body : Raw)
  deriving Repr, DecidableEq, BEq

def Raw.letE (dom : RawTy) (x body : Raw) : Raw := .app (.lam dom body) x

inductive Error where
  | unbound (index : Nat)
  | typeParam (index bound : Nat)
  | unknownType (id : Id)
  | unknownConst (id : Id)
  | arity (id : Id) (expected actual : Nat)
  | notFunction (actual : RawTy)
  | mismatch (expected actual : RawTy)
  | conflict (id : Id)
  | badNative (id : Id)
  | targetMismatch
  | roundTrip
  deriving Repr, DecidableEq, BEq

abbrev Result := Except Error

def resolve {α : Type} (key : α → Id) (id : Id) (xs : List α) : Option {x // x ∈ xs} :=
  xs.attach.find? (fun x => key x.val == id)

def vectorOfList {α : Type} (id : Id) (k : Nat) (xs : List α) : Result (Fin k → α) :=
  match k, xs with
  | 0, [] => .ok Fin.elim0
  | k, xs =>
    if h : xs.length = k then .ok (tabulate _ (fun i => xs.get (i.cast h.symm)))
    else .error (.arity id k xs.length)

mutual
def RawTy.check (S : TypeSig) (n : Nat) : RawTy → Result (Ty S n)
  | .prop => .ok .prop
  | .param i => if h : i < n then .ok (.param ⟨i, h⟩) else .error (.typeParam i n)
  | .arr a b => do return .arr (← a.check S n) (← b.check S n)
  | .ctor id args => do
    let some c := resolve TypeDecl.id id S | throw (.unknownType id)
    return .con c (← vectorOfList id c.val.arity (← args.check S n))
def RawArgs.check (S : TypeSig) (n : Nat) : RawArgs → Result (List (Ty S n))
  | .nil => .ok []
  | .cons a as => do return (← a.check S n) :: (← as.check S n)
end

def Ty.erase {S : TypeSig} {n : Nat} : Ty S n → RawTy
  | .param i => .param i
  | .prop => .prop
  | .arr a b => .arr a.erase b.erase
  | .con c ts => .con c.val.id (List.ofFn fun i => (ts i).erase)

variable {s : Signature} {n : Nat}

def Term.erase {Γ : Ctx s n} {a : Ty s.types n} : Term s n Γ a → Raw
  | .var v => .var v.index
  | .const c args => .const c.val.id (List.ofFn fun i => (args i).erase)
  | .app f x => .app f.erase x.erase
  | .lam (a := dom) body => .lam dom.erase body.erase

def lookupVar {α : Type} (Γ : List α) (i : Nat) : Option (Σ a, Var Γ a) :=
  match Γ, i with
  | [], _ => none
  | a :: _, 0 => some ⟨a, .here⟩
  | _ :: Δ, j+1 => (lookupVar Δ j).map fun ⟨a, v⟩ => ⟨a, .there v⟩

abbrev Inferred (s : Signature) (n : Nat) (Γ : Ctx s n) := Σ a, Term s n Γ a

def infer (s : Signature) (n : Nat) (Γ : Ctx s n) : Raw → Result (Inferred s n Γ)
  | .var i => do
    let some ⟨a, v⟩ := lookupVar Γ i | throw (.unbound i)
    return ⟨a, .var v⟩
  | .const id args => do
    let some c := resolve Decl.id id s.consts | throw (.unknownConst id)
    let ts ← args.mapM (RawTy.check s.types n)
    let θ ← vectorOfList id c.val.scheme.params ts
    return ⟨_, .const c θ⟩
  | .app f x => do
    let ⟨t, f'⟩ ← infer s n Γ f
    match t, f' with
    | .arr a b, fn =>
      let ⟨u, arg⟩ ← infer s n Γ x
      if h : u = a then return ⟨b, .app fn (h ▸ arg)⟩
      else throw (.mismatch a.erase u.erase)
    | other, _ => throw (.notFunction other.erase)
  | .lam dom body => do
    let a ← dom.check s.types n
    let ⟨b, t⟩ ← infer s n (a :: Γ) body
    return ⟨.arr a b, .lam t⟩

structure Checked (s : Signature) (n : Nat) (Γ : Ctx s n) (input : Raw) where
  ty : Ty s.types n
  term : Term s n Γ ty
  faithful : term.erase = input

def check (s : Signature) (n : Nat) (Γ : Ctx s n) (input : Raw) :
    Result (Checked s n Γ input) := do
  let ⟨ty, term⟩ ← infer s n Γ input
  if h : term.erase = input then return ⟨ty, term, h⟩
  else throw .roundTrip

def checkAs (s : Signature) (n : Nat) (Γ : Ctx s n) (input : Raw) (ty : Ty s.types n) :
    Result {t : Term s n Γ ty // t.erase = input} := do
  let ⟨a, t, h⟩ ← check s n Γ input
  if e : a = ty then
    return e ▸ (⟨t, h⟩ : {u : Term s n Γ a // u.erase = input})
  else throw (.mismatch ty.erase a.erase)

def typeOf (s : Signature) (input : Raw) : Result RawTy := do
  return (← check s 0 [] input).ty.erase

end Alaya

namespace Alaya

/-- Extract only on evidence of a successful check. No fallback term or panic. -/
def readTerm (s : Signature) (n : Nat) (Γ : Ctx s n) (raw : Raw) (a : Ty s.types n)
    (ok : (checkAs s n Γ raw a).toOption.isSome = true := by rfl) : Term s n Γ a :=
  ((checkAs s n Γ raw a).toOption.get ok).val

theorem erase_readTerm (s : Signature) (n : Nat) (Γ : Ctx s n) (raw : Raw) (a : Ty s.types n)
    (ok : (checkAs s n Γ raw a).toOption.isSome = true) :
    (readTerm s n Γ raw a ok).erase = raw :=
  ((checkAs s n Γ raw a).toOption.get ok).property

theorem checker_complete {s : Signature} {n : Nat} {Γ : Ctx s n} {a : Ty s.types n}
    (types : (s.types.map TypeDecl.id).Nodup)
    (consts : (s.consts.map Decl.id).Nodup) (x : Term s n Γ a) :
    (checkAs s n Γ x.erase a).toOption.isSome := by
  sorry

end Alaya
