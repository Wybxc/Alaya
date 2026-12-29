import Alaya.Spec.Equations
import Laws.Math.Tree

/-! Define a polymorphic tree function by its two constructor equations. -/

namespace AlayaTest.Math.Definitions
open Alaya Laws.Math.Inputs Laws.Math.Trees

def foldView : Eliminator where
  typeId := "Tree"
  constructors := ["Tree.leaf", "Tree.node"]
  operator := "Tree.fold"
  kind := .fold

/-- In the node branch the left child is variable one and the right child is zero. -/
def sizeEquations : Equations where
  id := "Tree.size"
  typeParams := 1
  typeArgs := [.param 0]
  result := N
  branches :=
    let call := fun i => Raw.app (.const "Tree.size" [.param 0]) (.var i)
    [⟨"Tree.leaf", num 1⟩,
     ⟨"Tree.node", .app (.const "Nat.succ") (bin "Nat.add" (call 1) (call 0))⟩]

/-- Publish the new function only if both lowering and checking succeeded. -/
def withSize : Except EquationError (Library model) :=
  match sizeEquations.check sig foldView with
  | .ok ⟨_, d⟩ => .ok (lib.define d)
  | .error e => .error e

end AlayaTest.Math.Definitions
