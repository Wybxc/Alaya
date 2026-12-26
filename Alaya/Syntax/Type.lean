import Alaya.Syntax.Raw

/-! Type codes over an open collection of constructors. -/

namespace Alaya

/-- A type constructor with a fixed arity and a Lean name for reflection. -/
structure TypeDecl where
  id : Id
  arity : Nat
  native : String
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq

abbrev TypeSig := List TypeDecl
abbrev TypeKey (S : TypeSig) := { d : TypeDecl // d ∈ S }

/-- Types with exactly `n` available parameters. A constructor key carries its membership proof. -/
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

/-- Simultaneously instantiate the parameters of a type. -/
def inst (θ : Fin n → Ty S m) : Ty S n → Ty S m
  | .param i => θ i
  | .con c ts => .con c (tabulate _ (fun i => (ts i).inst θ))
  | .prop => .prop
  | .arr a b => .arr (a.inst θ) (b.inst θ)

/-- Reuse a type in a larger table of constructors. -/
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

/-- Forget constructor membership and arity proofs. -/
def Ty.erase {S : TypeSig} {n : Nat} : Ty S n → RawTy
  | .param i => .param i
  | .prop => .prop
  | .arr a b => .arr a.erase b.erase
  | .con c ts => .con c.val.id (List.ofFn fun i => (ts i).erase)

end Alaya
