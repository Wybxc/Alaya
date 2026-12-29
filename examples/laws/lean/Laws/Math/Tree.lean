import Laws.Math.Inputs
import Alaya.Library.Prelude
import Alaya.Module.Linking
import Alaya.Typing.Checker

/-! A client-defined inductive and its eliminator. No change to Ty, Term or denote. -/
namespace Laws.Math.Trees
open Alaya

inductive Tree (A : Type) where
  | leaf (x : A)
  | node (l r : Tree A)
  deriving Repr, DecidableEq

def Tree.fold {A B : Type} (onLeaf : A → B) (onNode : B → B → B) : Tree A → B
  | .leaf a => onLeaf a
  | .node l r => onNode (l.fold onLeaf onNode) (r.fold onLeaf onNode)

def treeD : TypeDecl := ⟨"Tree", 1, "Laws.Math.Trees.Tree"⟩
def types : TypeSig := treeD :: Prelude.types
theorem incl : Prelude.types ⊆ types := fun _ h => List.mem_cons_of_mem _ h

def model : TypeInterp types := Prelude.model.extend treeD (fun η => Tree (η ⟨0, by decide⟩))

theorem compat : TypeCompatible incl Prelude.model model :=
  TypeInterp.extend_compatible (d := treeD) Prelude.model
    (fun η => Tree (η ⟨0, by decide⟩))
    (by decide)

def tree {n : Nat} (a : Ty types n) : Ty types n :=
  .con ⟨treeD, by simp [types]⟩ (tabulate _ (fun _ => a))
def nat {n : Nat} : Ty types n :=
  .con ⟨Arithmetic.natD, by simp [types, Prelude.types, Arithmetic.types]⟩ Fin.elim0

def entries : List (Entry model) := [
  ⟨⟨"Tree.leaf", "leaf", "Laws.Math.Trees.Tree.leaf", 1, .param 0 ⇒ᵀ tree (.param 0)⟩,
    fun η => @Tree.leaf (η 0)⟩,
  ⟨⟨"Tree.node", "node", "Laws.Math.Trees.Tree.node", 1,
      tree (.param 0) ⇒ᵀ tree (.param 0) ⇒ᵀ tree (.param 0)⟩,
    fun η => @Tree.node (η 0)⟩,
  ⟨⟨"Tree.fold", "fold", "Laws.Math.Trees.Tree.fold", 2,
      (.param 0 ⇒ᵀ .param 1) ⇒ᵀ (.param 1 ⇒ᵀ .param 1 ⇒ᵀ .param 1) ⇒ᵀ
        tree (.param 0) ⇒ᵀ .param 1⟩,
    fun η => @Tree.fold (η 0) (η 1)⟩
]

def lib : Library model := ⟨entries ++ Prelude.lib.entries.map (Entry.lift compat)⟩
abbrev sig := lib.sig
abbrev I := lib.interp

theorem embedding : Embedding Prelude.sig sig where
  types := incl
  decls c := by
    obtain ⟨e, he, eq⟩ := List.mem_map.mp c.property
    rw [← eq]
    exact List.mem_map.mpr ⟨e.lift compat,
      List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩), rfl⟩

open Inputs
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Count every constructor. The input function is polymorphic in the label. -/
def sizeIR : Raw := bin "Tree.fold"
  (.lam (.param 0) (num 1))
  (.lam N (.lam N (.app (.const "Nat.succ") (bin "Nat.add" (.var 1) (.var 0)))))
  [.param 0, N]

def sizeTerm := readTerm sig 1 [] sizeIR (tree (.param 0) ⇒ᵀ nat)

def size {A : Type} : Tree A → Nat :=
  denote I (fun _ => A) Env.empty sizeTerm

theorem size_fold {A : Type} :
    @size A = Tree.fold (fun _ => 1) (fun l r => Nat.succ (l + r)) := rfl

@[simp] theorem size_leaf {A : Type} (x : A) : size (.leaf x) = 1 := by
  rw [size_fold]; rfl

@[simp] theorem size_node {A : Type} (l r : Tree A) :
    size (.node l r) = Nat.succ (size l + size r) := by
  rw [size_fold]; rfl

end Laws.Math.Trees
