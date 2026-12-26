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

end Alaya
