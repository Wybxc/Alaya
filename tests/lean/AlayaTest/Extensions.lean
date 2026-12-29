import AlayaTest.Math
import Alaya.Language.Audit

namespace AlayaTest.Extensions
open Alaya Laws.Math AlayaTest.Math

#guard (typeOf Trees.sig Inputs.even).toOption == some (.arr Laws.Math.Inputs.N .prop)
#guard (check Trees.sig 1 [] Trees.sizeIR).toOption.isSome
#guard !(check Prelude.sig 1 [] Trees.sizeIR).toOption.isSome
#guard (Support.TreeFacts.facts.map (·.id)) == ["Tree.fold_leaf", "Tree.fold_node", "Tree.induction"]
#guard (Support.TreeFacts.leafEq.matches Support.TreeFacts.leafLaw)
#guard (Support.TreeFacts.nodeEq.matches Support.TreeFacts.nodeLaw)
#guard (Support.TreeFacts.inductionFact.matches Support.TreeFacts.inductionLaw)
#guard !(Support.TreeFacts.nodeEq.matches Support.TreeFacts.leafLaw)

example : Trees.size (.node (.leaf true) (.node (.leaf false) (.leaf true))) = 5 := by
  simp

example : (Modules.source.promote Modules.intoRight).erase = Modules.source.erase :=
  erase_promote _ _
example : (Modules.source.promote Modules.intoLeft).erase = Modules.source.erase :=
  erase_promote _ _

def liftedEven := AlayaTest.Math.evenTerm.lift Trees.embedding
#guard liftedEven.erase == Inputs.even

def leafIR : Raw := quote%[Trees.lib] (Trees.Tree.leaf 2)
example : leafIR = .app (.const "Tree.leaf" [Laws.Math.Inputs.N]) (Laws.Math.Inputs.num 2) := rfl
def leaf : Trees.Tree Nat := unquote%[Trees.lib] leafIR
example : leaf = .leaf 2 := rfl

def verifiedLeaf : ClosedCorrespondence Trees.I leafIR (Trees.tree Trees.nat) leaf :=
  Correspondence.ofCheck rfl rfl

run_meta Alaya.Language.audit [
  ``Support.TreeFacts.leafEq, ``Support.TreeFacts.nodeEq, ``Support.TreeFacts.inductionFact,
  ``AlayaTest.Math.map_even, ``AlayaTest.Math.assocNat, ``AlayaTest.Math.assocBool,
  ``Modules.linkedLeft, ``Modules.linkedRight]

end AlayaTest.Extensions
