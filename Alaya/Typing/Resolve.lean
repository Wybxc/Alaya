import Alaya.Typing.Error
import Alaya.Syntax.Type

/-! Resolve identifiers and check type parameters and constructor arities. -/

namespace Alaya

/-- Find the first declaration with the given ID and retain proof of membership. -/
def resolve {α : Type} (key : α → Id) (id : Id) (xs : List α) : Option {x // x ∈ xs} :=
  xs.attach.find? (fun x => key x.val == id)

def vectorOfList {α : Type} (id : Id) (k : Nat) (xs : List α) : Result (Fin k → α) :=
  match k, xs with
  | 0, [] => .ok Fin.elim0
  | k, xs =>
    if h : xs.length = k then .ok (tabulate _ (fun i => xs.get (i.cast h.symm)))
    else .error (.arity id k xs.length)

abbrev TypeLookup (S : TypeSig) := Id → Option (TypeKey S)

def TypeLookup.linear (S : TypeSig) : TypeLookup S :=
  fun id => resolve TypeDecl.id id S

mutual
def RawTy.checkUsing {S : TypeSig} (findType : TypeLookup S) (n : Nat) : RawTy → Result (Ty S n)
  | .prop => .ok .prop
  | .param i => if h : i < n then .ok (.param ⟨i, h⟩) else .error (.typeParam i n)
  | .arr a b => do return .arr (← a.checkUsing findType n) (← b.checkUsing findType n)
  | .ctor id args => do
    let some c := findType id | throw (.unknownType id)
    return .con c (← vectorOfList id c.val.arity (← args.checkUsing findType n))
def RawArgs.checkUsing {S : TypeSig} (findType : TypeLookup S) (n : Nat) : RawArgs → Result (List (Ty S n))
  | .nil => .ok []
  | .cons a as => do return (← a.checkUsing findType n) :: (← as.checkUsing findType n)
end

def RawTy.check (S : TypeSig) (n : Nat) (a : RawTy) : Result (Ty S n) :=
  a.checkUsing (TypeLookup.linear S) n

def RawArgs.check (S : TypeSig) (n : Nat) (ts : RawArgs) : Result (List (Ty S n)) :=
  ts.checkUsing (TypeLookup.linear S) n

end Alaya
