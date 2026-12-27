import Alaya.Cli

/-! The interpretation owns the data type, its denotation and the small
constructor rules. The induction proving preservation lives in Rust. -/
namespace TreeOrder
open Alaya Alaya.Proof Alaya.Language

inductive Bst where
  | empty
  | node (left : Bst) (key : Int) (right : Bst)

open Bst

def insert : Bst → Int → Bst
  | empty, x => node empty x empty
  | node l k r, x => if x ≤ k then node (insert l x) k r else node l k (insert r x)

/-- Inclusive bounds allow duplicate keys. -/
def ordered : Bst → Int → Int → Prop
  | empty, _, _ => True
  | node l k r, lo, hi => (Int.le lo k ∧ Int.le k hi) ∧ (ordered l lo k ∧ ordered r k hi)

theorem induction (p : Bst → Prop) (base : p empty)
    (step : ∀ l k r, p l → p r → p (node l k r)) : ∀ t, p t :=
  Bst.rec (motive := p) base step
theorem unpack (l : Bst) (k : Int) (r : Bst) (lo hi : Int) :
    ordered (node l k r) lo hi →
    (Int.le lo k ∧ Int.le k hi) ∧ (ordered l lo k ∧ ordered r k hi) := id
theorem make (l : Bst) (k : Int) (r : Bst) (lo hi : Int) :
    Int.le lo k → Int.le k hi → ordered l lo k → ordered r k hi → ordered (node l k r) lo hi :=
  fun a b c d => ⟨⟨a,b⟩,c,d⟩
theorem emptyOrdered (lo hi : Int) : ordered empty lo hi := True.intro
theorem start (x : Int) : insert empty x = node empty x empty := rfl
theorem left (x : Int) (l : Bst) (k : Int) (r : Bst) (h : Int.le x k) :
    insert (node l k r) x = node (insert l x) k r := by
  rw [insert, ite_eq_left (show x ≤ k from h)]
theorem right (x : Int) (l : Bst) (k : Int) (r : Bst) (h : Int.lt k x) :
    insert (node l k r) x = node l k (insert r x) := by
  rw [insert, ite_eq_right (Int.not_le.mpr h)]

theorem scaleMono (a b k : Int) (ab : Int.le a b) (hk : Int.le (Int.ofNat 0) k) :
    Int.le (Int.mul a k) (Int.mul b k) :=
  Int.mul_le_mul_of_nonneg_right ab hk

def decl : TypeDecl := ⟨"Bst", 0, "TreeOrder.Bst"⟩
def types := decl :: Integers.types
def model := Integers.model.extend decl (fun _ => Bst)
theorem compatible : TypeCompatible (S := Integers.types) (T := types)
    (List.subset_cons_of_subset _ (List.Subset.refl _)) Integers.model model :=
  TypeInterp.extend_compatible _ _ (by decide)

def tree {n : Nat} : Ty types n := .con ⟨decl, by decide⟩ Fin.elim0
def int {n : Nat} : Ty types n := .con ⟨Integers.intD, by decide⟩ Fin.elim0
def library : Library model := ⟨[
  ⟨⟨"Bst.empty", "empty", "TreeOrder.Bst.empty", 0, tree⟩, fun _ => empty⟩,
  ⟨⟨"Bst.node", "node", "TreeOrder.Bst.node", 0, tree ⇒ᵀ int ⇒ᵀ tree ⇒ᵀ tree⟩, fun _ => node⟩,
  ⟨⟨"Bst.insert", "insert", "TreeOrder.insert", 0, tree ⇒ᵀ int ⇒ᵀ tree⟩, fun _ => insert⟩,
  ⟨⟨"Bst.ordered", "ordered", "TreeOrder.ordered", 0, tree ⇒ᵀ int ⇒ᵀ int ⇒ᵀ .prop⟩, fun _ => ordered⟩
] ++ Collections.lib.entries.map (Entry.lift compatible)⟩

def rules : List Rule := [
  rule%[library] "proof.cut" Alaya.Program.cut,
  rule%[library] "Int.le_cases" Catalog.leCases,
  rule%[library] "Int.le_of_lt" Catalog.leOfLt,
  rule%[library] "Int.le_trans" Catalog.intLeTrans,
  rule%[library] "Int.scale_mono" scaleMono,
  rule%[library] "Bst.induction" induction,
  rule%[library] "Bst.unpack" unpack,
  rule%[library] "Bst.make" make,
  rule%[library] "Bst.empty_ordered" emptyOrdered,
  rule%[library] "Bst.start" start,
  rule%[library] "Bst.left" left,
  rule%[library] "Bst.right" right]

def basis : Basis where
  interpretation := "search-tree/ordered/2"
  env := ⟨types, model, library, ``library, rules⟩
  families := [⟨"Bst", "Bst.induction", [
    ⟨"Empty", "Bst.empty", 0, []⟩, ⟨"Node", "Bst.node", 3, [0,2]⟩]⟩]
  covers := [⟨"Int.le_cases", 0, [("Ordered", 0), ("Reversed", 0)]⟩]
  defaults := []

end TreeOrder

def main := Alaya.Cli.library TreeOrder.basis #[`TreeOrder]
