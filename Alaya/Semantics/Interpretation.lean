import Alaya.Syntax.Signature

/-! Interpret type constructors and constants by Lean types and values. -/

namespace Alaya

/-- A choice of Lean type for each type parameter. -/
abbrev TyEnv (n : Nat) := Fin n → Type
/-- The Lean type denoted by each fully applied type constructor. -/
abbrev TypeInterp (S : TypeSig) := (c : TypeKey S) → TyEnv c.val.arity → Type

def Ty.interp {S : TypeSig} {n : Nat} (I : TypeInterp S) (η : TyEnv n) : Ty S n → Type
  | .param i => η i
  | .con c ts => I c (fun i => (ts i).interp I η)
  | .prop => Prop
  | .arr a b => a.interp I η → b.interp I η

theorem Ty.interp_inst {S : TypeSig} {m n : Nat} (I : TypeInterp S)
    (η : TyEnv m) (θ : Fin n → Ty S m) (t : Ty S n) :
    (t.inst θ).interp I η = t.interp I (fun i => (θ i).interp I η) := by
  induction t with
  | con c ts ih => simp only [inst, tabulate_eq]; exact congrArg (I c) (funext ih)
  | arr _ _ ha hb => simp only [inst, interp, ha, hb]
  | _ => rfl

/-- A typed implementation of every declaration in `s`. -/
structure Interpretation (s : Signature) where
  types : TypeInterp s.types
  value : (c : ConstKey s) → (η : TyEnv c.val.scheme.params) →
    c.val.scheme.body.interp types η

end Alaya
