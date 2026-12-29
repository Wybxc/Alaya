import Support.Reduction
import Laws.Math.Tree
import Alaya.Module.Fact

namespace Support.TreeFacts
open Alaya Laws.Math.Inputs Laws.Math.Trees

private def A := RawTy.param 0
private def R := RawTy.param 1
private def T := RawTy.con "Tree" [A]
private def leaf (x : Raw) := Raw.app (.const "Tree.leaf" [A]) x
private def node (x y : Raw) := bin "Tree.node" x y [A]
private def fold (f g x : Raw) := Raw.app (bin "Tree.fold" f g [A, R]) x
private def imp (p q : Raw) := bin "Imp" p q

def leafLaw : Raw :=
  all (.arr A R) (all (.arr R (.arr R R)) (all A
    (eq R (fold (.var 2) (.var 1) (leaf (.var 0))) (.app (.var 2) (.var 0)))))

def nodeLaw : Raw :=
  let recCall := fold (.var 3) (.var 2)
  all (.arr A R) (all (.arr R (.arr R R)) (all T (all T
    (eq R (recCall (node (.var 1) (.var 0)))
      (.app (.app (.var 2) (recCall (.var 1))) (recCall (.var 0)))))))

def inductionLaw : Raw :=
  let base := all A (.app (.var 1) (leaf (.var 0)))
  let p := Raw.app (.var 2)
  let step := all T (all T (imp (p (.var 1)) (imp (p (.var 0))
    (p (node (.var 1) (.var 0))))))
  all (.arr T .prop) (imp base (imp step (all T (.app (.var 1) (.var 0)))))

private def leafTerm := readTerm sig 2 [] leafLaw .prop (by decide +kernel)
private def nodeTerm := readTerm sig 2 [] nodeLaw .prop (by decide +kernel)
private def inductionTerm := readTerm sig 1 [] inductionLaw .prop (by decide +kernel)

-- Only the correspondence proofs need to reduce the checked syntax.
attribute [local irreducible] leafTerm nodeTerm inductionTerm

private theorem leafMeaning (η : TyEnv 2) :
    denote I η Env.empty leafTerm ↔
      ∀ (f : η 0 → η 1) (g : η 1 → η 1 → η 1) (x : η 0),
        Tree.fold f g (.leaf x) = f x := by
  run_tac Support.byReduction

private theorem nodeMeaning (η : TyEnv 2) :
    denote I η Env.empty nodeTerm ↔
      ∀ (f : η 0 → η 1) (g : η 1 → η 1 → η 1) (l r : Tree (η 0)),
        Tree.fold f g (.node l r) = g (Tree.fold f g l) (Tree.fold f g r) := by
  run_tac Support.byReduction

private theorem inductionMeaning (η : TyEnv 1) :
    denote I η Env.empty inductionTerm ↔
      ∀ p : Tree (η 0) → Prop, (∀ x, p (.leaf x)) →
        (∀ l r, p l → p r → p (.node l r)) → ∀ t, p t := by
  run_tac Support.byReduction

def leafEq : Fact I where
  id := "Tree.fold_leaf"
  params := 2
  statement := leafTerm
  proof η := (leafMeaning η).mpr (fun _ _ _ => rfl)

def nodeEq : Fact I where
  id := "Tree.fold_node"
  params := 2
  statement := nodeTerm
  proof η := (nodeMeaning η).mpr (fun _ _ _ _ => rfl)

theorem treeInduction {α : Type} (p : Tree α → Prop) (base : ∀ x, p (.leaf x))
    (step : ∀ l r, p l → p r → p (.node l r)) (t : Tree α) : p t := by
  induction t with
  | leaf x => exact base x
  | node l r ihl ihr => exact step l r ihl ihr

def inductionFact : Fact I where
  id := "Tree.induction"
  params := 1
  statement := inductionTerm
  proof η := (inductionMeaning η).mpr treeInduction

def facts : List (Fact I) := [leafEq, nodeEq, inductionFact]

end Support.TreeFacts
