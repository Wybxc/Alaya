import Svr.Logic.Derived.Primitive

/-! Bounded substitution for the proposal of loop annotations and
functional postconditions. Every proposal is subsequently proved by
the program logic. Losing an expression loses precision only. -/
namespace Svr.VC.Symbolic
open Svr.Rust Svr.Semantics Svr.Logic

abbrev Env := Nat → Option (Scalar × Nat)

def subst (env : Env) : Scalar → Option (Scalar × Nat)
  | .num n => some (.num n, 1)
  | .slot i => env i
  | .bin op a b => do
    let (left, l) ← subst env a
    let (right, r) ← subst env b
    guard (l + r < 64)
    return (.bin op left right, l + r + 1)

def replace (env : Env) (base : Nat) (xs : List (Option (Scalar × Nat))) : Env :=
  fun i => if base ≤ i && i < base + xs.length then xs[i-base]?.join else env i

def writes : Action → List Nat
  | .clear base width _ => List.range' base width
  | .formIndex base .. | .allocArray base .. | .allocate base .. | .loadIndex base .. => [base]
  | .rmw _ base _ _ dest _ => [base,dest]
  | .assign base types .. => List.range' base types.length
  | .call _ _ d => d.loans ++ List.range' d.dest d.result.length
  | _ => []

def update (env : Env) (a : Action) : Env :=
  match a with
  | .rmw op base _ arg dest _ =>
    let next := if op == .swap then subst env arg else none
    replace (replace env base [next]) dest [env base]
  | .assign base _ rhs _ => replace env base ((exactFields rhs).map (subst env))
  | _ => fun i => if (writes a).contains i then none else env i

def change (i : Nat) : Scalar → Option Int
  | .slot j => if j == i then some 0 else none
  | .bin .add a (.num n) | .bin .add (.num n) a => (change i a).map (· + n)
  | .bin .sub a (.num n) => (change i a).map (· - n)
  | _ => none

end Svr.VC.Symbolic
