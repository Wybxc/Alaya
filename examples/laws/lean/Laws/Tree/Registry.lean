import Laws.Math.Tree
import Alaya.Language.Basis

/-! Import the upstream polymorphic type, its fold, and size by denotation.
The extension uses their original native interpretation. Register the
equations and eliminator by checked quotation of their theorem types. -/
namespace Laws.Tree.Registry
open Alaya Laws.Math Laws.Math.Trees Alaya.Proof Alaya.Language

def mirror {A : Type} : Tree A → Tree A :=
  Tree.fold Tree.leaf (fun l r => Tree.node r l)

def library : Library Trees.model := ⟨[
  ⟨⟨"Tree.mirror", "mirror", "Laws.Tree.Registry.mirror", 1,
      tree (.param 0) ⇒ᵀ tree (.param 0)⟩, fun η => @mirror (η 0)⟩,
  ⟨⟨"Tree.size", "size", "Laws.Math.Trees.size", 1,
      tree (.param 0) ⇒ᵀ Trees.nat⟩, fun η => @Trees.size (η 0)⟩
] ++ Trees.lib.entries⟩

theorem foldLeaf (A R : Type) (f : A → R) (g : R → R → R) (x : A) :
    (Tree.leaf x).fold f g = f x := rfl

theorem foldNode (A R : Type) (f : A → R) (g : R → R → R) (x y : Tree A) :
    (x.node y).fold f g = g (x.fold f g) (y.fold f g) := rfl

theorem induction (A : Type) (p : Tree A → Prop) (leaf : ∀ a, p (.leaf a))
    (node : ∀ x y, p x → p y → p (.node x y)) : ∀ t, p t :=
  Tree.rec (motive := p) leaf node

theorem mirrorLeaf (A : Type) (x : A) : mirror (.leaf x) = .leaf x := rfl
theorem mirrorNode (A : Type) (x y : Tree A) :
    mirror (x.node y) = (mirror y).node (mirror x) := rfl

theorem sizeNode (A : Type) (x y : Tree A) :
    size (x.node y) = Nat.succ (Nat.add (size x) (size y)) := Trees.size_node _ _

theorem commute (x y : Nat) : Nat.add x y = Nat.add y x := Nat.add_comm _ _

def rules : List Rule := [
  rule%[library] "Tree.fold_leaf" foldLeaf,
  rule%[library] "Tree.fold_node" foldNode,
  rule%[library] "Tree.induction" induction,
  rule%[library] "Tree.size_leaf" Trees.size_leaf,
  rule%[library] "Tree.size_node" sizeNode,
  rule%[library] "Tree.mirror_leaf" mirrorLeaf,
  rule%[library] "Tree.mirror_node" mirrorNode,
  rule%[library] "Nat.add_comm" commute,
  rule%[library] "proof.cut" Alaya.Logic.cut
]

def profile : Basis where
  interpretation := "svr/trees/1"
  env := ⟨Trees.types, Trees.model, library, ``library, rules⟩
  families := [⟨"Tree", "Tree.induction", [
    ⟨"Leaf", "Tree.leaf", 1, []⟩, ⟨"Node", "Tree.node", 2, [0,1]⟩]⟩]
  defaults := ["Tree.mirror_leaf", "Tree.mirror_node", "Tree.size_leaf", "Tree.size_node"]

run_meta Alaya.Language.audit [``Trees.size_fold, ``Trees.size_leaf, ``sizeNode, ``induction, ``foldLeaf, ``foldNode]

end Laws.Tree.Registry
