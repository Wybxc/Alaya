import Alaya.Syntax.Raw

/-! Raw term constructors shared by the tree interpretation and its clients. -/
namespace Laws.Math.Inputs
open Alaya
open Raw

def N : RawTy := .con "Nat"
def num : Nat → Raw
  | 0 => .const "Nat.zero"
  | n + 1 => .app (.const "Nat.succ") (num n)
def bin (id : Id) (x y : Raw) (args : List RawTy := []) : Raw :=
  .app (.app (.const id args) x) y
def eq (a : RawTy) (x y : Raw) := bin "Eq" x y [a]
def all (a : RawTy) (p : Raw) := app (.const "Forall" [a]) (lam a p)

end Laws.Math.Inputs
