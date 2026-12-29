import Alaya.Library.Collections

/-! A mathematical syntax of arithmetic expressions. This example is a
verifier-owned library, independent of the implementation of proof search.
There is deliberately no relation here claiming execution of a Rust binary. -/
namespace Validation.Math.Expressions
open Alaya

inductive Expr where
  | const (n : Int)
  | var (index : Nat)
  | add (x y : Expr)
  | mul (x y : Expr)

namespace Expr

def eval : Expr → (Nat → Int) → Int
  | .const c, _ => c
  | .var i, env => env i
  | .add x y, env => Int.add (eval x env) (eval y env)
  | .mul x y, env => Int.mul (eval x env) (eval y env)

def smartAdd (x y : Expr) : Expr :=
  match y with
  | .const 0 => x
  | _ => .add x y

def simplify : Expr → Expr
  | .const c => .const c
  | .var i => .var i
  | .add x y => smartAdd x.simplify y.simplify
  | .mul x y => .mul x.simplify y.simplify

def subst (σ : Nat → Expr) : Expr → Expr
  | .const c => .const c
  | .var i => σ i
  | .add x y => .add (subst σ x) (subst σ y)
  | .mul x y => .mul (subst σ x) (subst σ y)

end Expr

def exprD : TypeDecl := ⟨"Expr", 0, "Validation.Math.Expressions.Expr"⟩
def types := exprD :: Integers.types
def model : TypeInterp types := Integers.model.extend exprD (fun _ => Expr)
def expr {n : Nat} : Ty types n := .con ⟨exprD, by simp [types]⟩ Fin.elim0
def nat {n : Nat} : Ty types n := Integers.nat.lift (List.subset_cons_of_subset _ (List.Subset.refl _))
def int {n : Nat} : Ty types n := Integers.int.lift (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem compatible : TypeCompatible (S := Integers.types) (T := types)
    (List.subset_cons_of_subset _ (List.Subset.refl _)) Integers.model model :=
  TypeInterp.extend_compatible _ _ (by decide)

def entries : List (Entry model) := [
  ⟨⟨"Expr.const", "const", "Validation.Math.Expressions.Expr.const", 0, int ⇒ᵀ expr⟩, fun _ => Expr.const⟩,
  ⟨⟨"Expr.var", "var", "Validation.Math.Expressions.Expr.var", 0, nat ⇒ᵀ expr⟩, fun _ => Expr.var⟩,
  ⟨⟨"Expr.add", "add", "Validation.Math.Expressions.Expr.add", 0, expr ⇒ᵀ expr ⇒ᵀ expr⟩, fun _ => Expr.add⟩,
  ⟨⟨"Expr.mul", "mul", "Validation.Math.Expressions.Expr.mul", 0, expr ⇒ᵀ expr ⇒ᵀ expr⟩, fun _ => Expr.mul⟩,
  ⟨⟨"Expr.eval", "eval", "Validation.Math.Expressions.Expr.eval", 0,
      expr ⇒ᵀ (nat ⇒ᵀ int) ⇒ᵀ int⟩, fun _ => Expr.eval⟩,
  ⟨⟨"Expr.smartAdd", "smartAdd", "Validation.Math.Expressions.Expr.smartAdd", 0,
      expr ⇒ᵀ expr ⇒ᵀ expr⟩, fun _ => Expr.smartAdd⟩,
  ⟨⟨"Expr.simplify", "simplify", "Validation.Math.Expressions.Expr.simplify", 0,
      expr ⇒ᵀ expr⟩, fun _ => Expr.simplify⟩,
  ⟨⟨"Expr.subst", "subst", "Validation.Math.Expressions.Expr.subst", 0,
      (nat ⇒ᵀ expr) ⇒ᵀ expr ⇒ᵀ expr⟩, fun _ => Expr.subst⟩
]

def lib : Library model := ⟨entries ++ Collections.lib.entries.map (Entry.lift compatible)⟩

end Validation.Math.Expressions
