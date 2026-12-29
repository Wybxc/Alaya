import AlayaTest.Math
import Alaya.Language.Audit

namespace AlayaTest.Extensions
open Alaya

#guard (typeOf Trees.sig Inputs.even).toOption == some (.arr Inputs.N .prop)
#guard (check Trees.sig 1 [] Trees.sizeIR).toOption.isSome
#guard !(check Prelude.sig 1 [] Trees.sizeIR).toOption.isSome
#guard (Trees.facts.map (·.id)) == ["Tree.fold_leaf", "Tree.fold_node", "Tree.induction"]
#guard (Trees.leafEq.matches Trees.leafLaw)
#guard (Trees.nodeEq.matches Trees.nodeLaw)
#guard (Trees.inductionFact.matches Trees.inductionLaw)
#guard !(Trees.nodeEq.matches Trees.leafLaw)

example : Trees.size (.node (.leaf true) (.node (.leaf false) (.leaf true))) = 5 := by
  simp

example : (Modules.source.promote Modules.intoRight).erase = Modules.source.erase :=
  erase_promote _ _
example : (Modules.source.promote Modules.intoLeft).erase = Modules.source.erase :=
  erase_promote _ _

def liftedEven := AlayaTest.Math.evenTerm.lift Trees.embedding
#guard liftedEven.erase == Inputs.even

def leafIR : Raw := quote%[Trees.lib] (Trees.Tree.leaf 2)
example : leafIR = .app (.const "Tree.leaf" [Inputs.N]) (Inputs.num 2) := rfl
def leaf : Trees.Tree Nat := unquote%[Trees.lib] leafIR
example : leaf = .leaf 2 := rfl

def verifiedLeaf : ClosedCorrespondence Trees.I leafIR (Trees.tree Trees.nat) leaf :=
  Correspondence.ofCheck rfl rfl

run_meta Alaya.Language.audit [
  ``Trees.leafEq, ``Trees.nodeEq, ``Trees.inductionFact,
  ``AlayaTest.Math.map_even, ``AlayaTest.Math.assocNat, ``AlayaTest.Math.assocBool,
  ``Modules.linkedLeft, ``Modules.linkedRight]

end AlayaTest.Extensions
