import Alaya
import Alaya.Examples

open Lean Alaya

/- Gate a concrete claim by its transitive dependencies, even with holes in
other theorems in the same module. -/
run_cmd do
  let checked := [``Ty.interp_inst, ``Ty.interp_lift, ``erase_readTerm,
    ``denote_rename, ``denote_weaken, ``denote_subst, ``denote_beta,
    ``erase_promote, ``denote_promote, ``Modules.linkedLeft, ``Modules.linkedRight,
    ``Examples.map_even, ``Examples.appendAssoc, ``Examples.assocNat,
    ``Examples.assocBool, ``Examples.assocByInduction, ``Examples.addZeroFact,
    ``Examples.even_correspondence, ``Examples.even_spec, ``Examples.reified_exact,
    ``Examples.goal_exact, ``Examples.reflected_goal, ``Examples.reject_three,
    ``Examples.reject_swap, ``Examples.reject_add_one, ``Trees.leafEq, ``Trees.nodeEq,
    ``Trees.inductionFact, ``Trees.size_fold, ``Trees.size_leaf, ``Trees.size_node,
    ``normalization]
  for decl in checked do
    let deps ← collectAxioms decl
    for name in deps do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains name do
        throwError "{decl} depends on {name}"
  logInfo m!"{checked.length} declarations passed the M0 axiom audit"

#print axioms Alaya.Examples.even_correspondence
#print axioms Alaya.Trees.size_node
#print axioms Alaya.normalize_sound
#print axioms Alaya.denote_lift
#print axioms Alaya.Fact.lift
#print axioms Alaya.normalization
