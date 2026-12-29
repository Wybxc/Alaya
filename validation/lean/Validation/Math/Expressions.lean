import Validation.Math.ExpressionModel
import Alaya.Library.Proof

/-! A verifier profile for an external datatype. Neither simplification
soundness nor the substitution lemma is a rule of this profile. -/
namespace Validation.Math.Expressions
open Alaya
open Expr

theorem induction (P : Expr → Prop)
    (literal : ∀ c, P (const c)) (variableCase : ∀ i, P (var i))
    (addition : ∀ x y, P x → P y → P (add x y))
    (product : ∀ x y, P x → P y → P (mul x y)) : ∀ x, P x :=
  Expr.rec (motive := P) literal variableCase addition product

theorem evalSmartAdd (x y : Expr) (ρ : Nat → Int) :
    eval (smartAdd x y) ρ = Int.add (eval x ρ) (eval y ρ) := by
  unfold smartAdd
  split
  · exact (Int.add_zero _).symm
  · rfl

theorem evalConst (c : Int) (ρ : Nat → Int) :
    eval (const c) ρ = c := rfl
theorem evalVar (i : Nat) (ρ : Nat → Int) :
    eval (var i) ρ = ρ i := rfl
theorem evalAdd (x y : Expr) (ρ : Nat → Int) :
    eval (add x y) ρ = Int.add (eval x ρ) (eval y ρ) := rfl
theorem evalMul (x y : Expr) (ρ : Nat → Int) :
    eval (mul x y) ρ = Int.mul (eval x ρ) (eval y ρ) := rfl
theorem simpConst (c : Int) :
    simplify (const c) = const c := rfl
theorem simpVar (i : Nat) :
    simplify (var i) = var i := rfl
theorem simpAdd (x y : Expr) :
    simplify (add x y) = smartAdd (simplify x) (simplify y) := rfl
theorem simpMul (x y : Expr) :
    simplify (mul x y) = mul (simplify x) (simplify y) := rfl
theorem substConst (σ : Nat → Expr) (c : Int) :
    subst σ (const c) = const c := rfl
theorem substVar (σ : Nat → Expr) (i : Nat) :
    subst σ (var i) = σ i := rfl
theorem substAdd (σ : Nat → Expr) (x y : Expr) :
    subst σ (add x y) = add (subst σ x) (subst σ y) := rfl
theorem substMul (σ : Nat → Expr) (x y : Expr) :
    subst σ (mul x y) = mul (subst σ x) (subst σ y) := rfl

def rules : List Proof.Rule := [
  rule%[lib] "Expr.induction" induction,
  rule%[lib] "Expr.eval_smartAdd" evalSmartAdd,
  rule%[lib] "Expr.eval_const" evalConst,
  rule%[lib] "Expr.eval_var" evalVar,
  rule%[lib] "Expr.eval_add" evalAdd,
  rule%[lib] "Expr.eval_mul" evalMul,
  rule%[lib] "Expr.simplify_const" simpConst,
  rule%[lib] "Expr.simplify_var" simpVar,
  rule%[lib] "Expr.simplify_add" simpAdd,
  rule%[lib] "Expr.simplify_mul" simpMul,
  rule%[lib] "Expr.subst_const" substConst,
  rule%[lib] "Expr.subst_var" substVar,
  rule%[lib] "Expr.subst_add" substAdd,
  rule%[lib] "Expr.subst_mul" substMul
]

def environment : Proof.Environment :=
  ⟨types, model, lib, ``lib, rules ++ Proof.Catalog.rules⟩

end Validation.Math.Expressions
