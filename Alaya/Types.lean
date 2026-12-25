import Std

/-! Open, first-order type codes. Only arrows and Prop are privileged. -/
namespace Alaya

abbrev Id := String

structure TypeDecl where
  id : Id
  arity : Nat
  native : String
  deriving Repr, DecidableEq, BEq

abbrev TypeSig := List TypeDecl
abbrev TypeKey (S : TypeSig) := { d : TypeDecl // d ∈ S }

inductive Ty (S : TypeSig) (n : Nat) where
  | param : Fin n → Ty S n
  | con (c : TypeKey S) (args : Fin c.val.arity → Ty S n)
  | prop
  | arr : Ty S n → Ty S n → Ty S n

infixr:60 " ⇒ᵀ " => Ty.arr

/-- Choose the same computational representation for extensionally equal
argument vectors. This keeps kernel reduction through dependent casts cheap. -/
def tabulate {α : Type} : (k : Nat) → (Fin k → α) → Fin k → α
  | 0, _ => Fin.elim0
  | k + 1, f => Fin.cases (f 0) (tabulate k fun i => f i.succ)

@[simp] theorem tabulate_eq {α : Type} (k : Nat) (f : Fin k → α) : tabulate k f = f := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    funext i
    cases i using Fin.cases <;> simp [tabulate, ih]

namespace Ty
variable {S : TypeSig} {n m : Nat}

/-- Compare actual arguments pointwise after aligning their arities. -/
def dec (x y : Ty S n) : Decidable (x = y) := by
  cases x <;> cases y
  case param.param i j => exact decidable_of_iff (i = j) (by simp)
  case prop.prop => exact isTrue rfl
  case con.con k ts l us =>
    by_cases h : k = l
    · subst l
      letI : ∀ i, Decidable (ts i = us i) := fun i => dec (ts i) (us i)
      exact decidable_of_iff (∀ i, ts i = us i) (by simp [funext_iff])
    · exact isFalse (by simp [h])
  case arr.arr a b c d =>
    letI := dec a c
    letI := dec b d
    exact decidable_of_iff (a = c ∧ b = d) (by simp)
  all_goals exact isFalse (by intro h; cases h)
termination_by structural x

instance : DecidableEq (Ty S n) := dec

def inst (θ : Fin n → Ty S m) : Ty S n → Ty S m
  | .param i => θ i
  | .con c ts => .con c (tabulate _ (fun i => (ts i).inst θ))
  | .prop => .prop
  | .arr a b => .arr (a.inst θ) (b.inst θ)

def lift {T : TypeSig} (h : S ⊆ T) : Ty S n → Ty T n
  | .param i => .param i
  | .con c ts => .con ⟨c.val, h c.property⟩ (fun i => (ts i).lift h)
  | .prop => .prop
  | .arr a b => .arr (a.lift h) (b.lift h)

theorem lift_inst {T : TypeSig} (h : S ⊆ T) (θ : Fin n → Ty S m) (t : Ty S n) :
    (t.inst θ).lift h = (t.lift h).inst (fun i => (θ i).lift h) := by
  induction t with
  | con c ts ih => simp only [inst, lift, tabulate_eq]; exact congrArg _ (funext ih)
  | arr _ _ ha hb => simp only [inst, lift, ha, hb]
  | _ => rfl
end Ty

abbrev TyEnv (n : Nat) := Fin n → Type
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

structure Scheme (S : TypeSig) where
  params : Nat
  body : Ty S params
  deriving DecidableEq

structure Decl (S : TypeSig) where
  id : Id
  name : String
  native : String
  scheme : Scheme S
  deriving DecidableEq

structure Signature where
  types : TypeSig
  consts : List (Decl types)

abbrev ConstKey (s : Signature) := { d : Decl s.types // d ∈ s.consts }

structure Interpretation (s : Signature) where
  types : TypeInterp s.types
  value : (c : ConstKey s) → (η : TyEnv c.val.scheme.params) →
    c.val.scheme.body.interp types η

end Alaya
