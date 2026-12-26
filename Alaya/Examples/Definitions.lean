import Alaya.Spec.Equations
import Alaya.Examples.Tree

/-! Define a polymorphic tree function by its two constructor equations. -/

namespace Alaya.Trees
open Inputs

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

end Alaya.Trees
