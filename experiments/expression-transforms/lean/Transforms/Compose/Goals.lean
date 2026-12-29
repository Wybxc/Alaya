import Transforms.Substitution.Interface
import Transforms.Replay.Checker

/-! The verifier fixes ordinary arithmetic syntax. Neither the source
expressions nor the filled or simplified trees are trusted inputs. -/
namespace Transforms.Compose
open Alaya Alaya.Proof Transforms.Replay

def subName : Lean.Name := `Transforms.Substitution.correct
def subID := "svr.transform.substitute.correct/v1"
def allowed := [subID, ruleID]

def bind (name : String) (value body result : Raw) : Claim where
  name := name
  target := all envTy (equality (.con "Int") (.app (.lam (.con "Int") body) value) result)
  allowed := allowed

def copyGoal : Claim :=
  let x := variableAt 0
  let y := variableAt 1
  let z := Raw.var 0
  let free := Raw.app (.var 1) (numeral 1)
  let pad := fun t => add t (literal 0)
  bind "copy" (pad x) (pad (add (mul z (pad free)) (pad z))) (add (mul x y) x)

def captureGoal : Claim :=
  let x := variableAt 0
  let y := variableAt 1
  let free := Raw.app (.var 1) (numeral 0)
  bind "capture" (add y (literal 0)) (mul free (add (.var 0) (literal 0))) (mul x y)

def unusedGoal : Claim :=
  let free := Raw.app (.var 1) (numeral 2)
  bind "unused" (mul (literal (-7)) (variableAt 0)) (add free (literal 0)) (variableAt 2)

def suite : List Claim := [copyGoal, captureGoal, unusedGoal]

/-- Inside the let-body, slot occurrences stand for the local integer.
All other variables use the outer environment at de Bruijn index one. -/
def underBinder (slot : Nat) : Tree → Raw
  | .var i => if i = slot then .var 0 else .app (.var 1) (numeral i)
  | .const n => literal n
  | .add a b => add (underBinder slot a) (underBinder slot b)
  | .mul a b => mul (underBinder slot a) (underBinder slot b)

deriving instance Lean.ToExpr for Substitution.Request

structure Receipt where
  rules : List String
  request : Substitution.Request
  intermediate : Tree
  output : Tree
  firstDepth : Nat
  secondDepth : Nat
  deriving Lean.ToExpr

def Receipt.target (r : Receipt) :=
  (bind "" (reflect r.request.value) (underBinder r.request.slot r.request.input)
    (reflect r.output)).target

def Receipt.first (r : Receipt) :=
  Substitution.execute Substitution.code r.request.slot r.request.value r.firstDepth r.request.input

def Receipt.second (r : Receipt) :=
  Runtime.run Runtime.simplify r.secondDepth r.intermediate

def permitted (c : Claim) (r : Receipt) :=
  c.params == 0 && c.context.vars.isEmpty && c.context.hypotheses.isEmpty &&
    c.definitions.isEmpty && c.allowed == allowed && r.rules == allowed

/-- Even beta-equivalent syntax cannot replace the exact original input.
Both equations and the final interpretation are part of the proposition. -/
structure Verified (c : Claim) (r : Receipt) : Prop where
  policy : permitted c r = true
  syntaxEq : c.target = r.target
  legal : Substitution.fits r.request = true
  substituted : r.first = .ok r.intermediate
  simplified : r.second = .ok r.output
  conclusion : c.holds Collections.lib

end Transforms.Compose
