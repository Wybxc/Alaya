import Alaya.Library.Proof
import Alaya.Protocol.Proof
import Transforms.Runtime.Interface

/-! Verifier input. No results of simplification or proof search are used
to define these arithmetic identities. -/
namespace Transforms.Replay
open Alaya Alaya.Proof

private def small : Nat → Raw
  | 0 => .const "Nat.zero"
  | n+1 => .app (.const "Nat.succ") (small n)

def numeral (n : Nat) : Raw :=
  if h : n ≤ 8 then small n
  else
    let even := binary "Nat.mul" (small 2) (numeral (n / 2))
    if n % 2 = 0 then even else .app (.const "Nat.succ") even
termination_by n
decreasing_by omega

def literal : Int → Raw
  | .ofNat n => .app (.const "Int.ofNat") (numeral n)
  | .negSucc n => .app (.const "Int.negSucc") (numeral n)

def variableAt (n : Nat) : Raw := .app (.var 0) (numeral n)
def add := binary "Int.add"
def mul := binary "Int.mul"
def envTy : RawTy := .arr (.con "Nat") (.con "Int")

def identity (name : String) (lhs rhs : Raw) : Claim where
  name := name
  target := all envTy (equality (.con "Int") lhs rhs)
  allowed := ["Int.add_zero"]

private def pad (a : Raw) := add a (literal 0)

def singleGoal := identity "single" (pad (variableAt 0)) (variableAt 0)

def polynomialGoal : Claim :=
  let x := variableAt 0
  let y := variableAt 1
  let z := variableAt 2
  let m := literal (-3)
  let p := add (mul x y) (mul z m)
  identity "polynomial"
    (pad (add (mul (pad x) (pad (pad y))) (pad (mul (add z (pad (literal 0))) (pad m))))) p

def suite : List Claim :=
  let x := variableAt 0
  let y := variableAt 1
  let z := variableAt 2
  let m := literal (-3)
  [singleGoal,
   identity "addition" (pad (add (pad x) (pad y))) (add x y),
   identity "product" (mul (add z (pad (literal 0))) (pad m)) (mul z m),
   polynomialGoal]

/-- Reverse translation for checking both endpoints of a proposed run. -/
def reflect : Laws.Math.Expressions.Expr → Raw
  | .const c => literal c
  | .var i => variableAt i
  | .add l r => add (reflect l) (reflect r)
  | .mul l r => mul (reflect l) (reflect r)

end Transforms.Replay
