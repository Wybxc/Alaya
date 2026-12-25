import Alaya.Examples.TreeFacts
import Alaya.Examples.Modules
import Alaya.Examples.Arithmetic

namespace AlayaTest.Extensions
open Alaya

#guard (typeOf Trees.sig Inputs.even).toOption == some (.arr Inputs.N .prop)
#guard (check Trees.sig 1 [] Trees.sizeIR).toOption.isSome
#guard !(check Prelude.sig 1 [] Trees.sizeIR).toOption.isSome
#guard (Trees.facts.map (·.id)) == ["Tree.fold_leaf", "Tree.fold_node", "Tree.induction"]
#guard (Trees.leafEq.replay Trees.leafLaw).toOption.isSome
#guard (Trees.nodeEq.replay Trees.nodeLaw).toOption.isSome
#guard (Trees.inductionFact.replay Trees.inductionLaw).toOption.isSome
#guard !(Trees.nodeEq.replay Trees.leafLaw).toOption.isSome

example : Trees.size (.node (.leaf true) (.node (.leaf false) (.leaf true))) = 5 := by
  simp

example : (Modules.source.promote Modules.intoRight).erase = Modules.source.erase :=
  erase_promote _ _
example : (Modules.source.promote Modules.intoLeft).erase = Modules.source.erase :=
  erase_promote _ _

def liftedEven := Examples.evenTerm.lift Trees.embedding
#guard liftedEven.erase == Inputs.even

end AlayaTest.Extensions
