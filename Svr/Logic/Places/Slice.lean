import Svr.Logic.Places.Ownership
import LifetimeLogic.Noel.Borrow

/-! A slice uses the same per-element semantic type as its owning array.
Offsets use the real data pointer and element stride, not the frame slot
holding the length. A focus operation returns a wand for the final value. -/
namespace Svr.Logic
open Svr.Semantics Svr.Rust Noel Ghost Memory
open scoped Noel.Logic

def SemanticType.elements {A : Type} [BI A] (T : SemanticType A) :
    (xs : List T.Refinement) → (T.array xs.length).Refinement
  | [] => ()
  | x :: xs => (x,T.elements xs)

namespace TypedPlace

variable {σ : Ghost.Signature} [InG σ HeapRole Piece]

def segment (σ : Ghost.Signature) (root : Field) (start : Int) :
    (n : Nat) → TypedPlace ((SemanticType.scalar (A := iProp σ) root.type).array n)
  | 0 => ⟨[],rfl⟩
  | n+1 => (scalar σ (elementAt root start)).product (segment σ root (start+1) n)

def slice (σ : Ghost.Signature) [InG σ HeapRole Piece] (root : Field) (start : Int)
    (xs : List (SemanticType.Bounded root.type)) : iProp σ :=
  (segment σ root start xs.length).owns ((SemanticType.scalar root.type).elements xs)

theorem slice_cons (root : Field) (i : Int) (x : SemanticType.Bounded root.type)
    (xs : List (SemanticType.Bounded root.type)) :
    slice σ root i (x :: xs) =
      (cell σ (elementAt root i) x.val ∗ₙ slice σ root (i+1) xs) := by
  have eq := product_owns (scalar σ (elementAt root i)) (segment σ root (i+1) xs.length)
    x ((SemanticType.scalar root.type).elements xs)
  rw [cell_eq]
  exact eq.trans (congrArg (fun P => P ∗ₙ slice σ root (i+1) xs)
    (scalar_owns (σ := σ) (elementAt root i) x))

/-- The context contains the prefix and suffix exactly once. A replacement
must be well typed, but need not equal the element originally borrowed. -/
theorem focus (root : Field) (i : Int) (before after : List (SemanticType.Bounded root.type))
    (x : SemanticType.Bounded root.type) :
    slice σ root i (before ++ x :: after) ⊢ₙ
      LifetimeLogic.Borrow.during Connectives.emp
        (fun y : SemanticType.Bounded root.type => cell σ (elementAt root (i+before.length)) y.val)
        (fun y => slice σ root i (before ++ y :: after)) x := by
  suffices frame : ∃ R : iProp σ, ∀ y : SemanticType.Bounded root.type,
      slice σ root i (before ++ y :: after) =
        (cell σ (elementAt root (i+before.length)) y.val ∗ₙ R) by
    obtain ⟨R,rebuild⟩ := frame
    refine LifetimeLogic.Borrow.lend (S := R) ?_ ?_
    · rw [rebuild]
    · intro y
      rw [BI.emp_sep.to_eq,rebuild]
      exact BI.sep_symm
  clear x
  induction before generalizing i with
  | nil => exact ⟨slice σ root (i+1) after,fun y => by simpa using slice_cons (σ := σ) root i y after⟩
  | cons a xs ih =>
    obtain ⟨R,step⟩ := ih (i+1)
    refine ⟨cell σ (elementAt root i) a.val ∗ₙ R,?_⟩
    intro y
    rw [List.cons_append,slice_cons,step,List.length_cons,
      show i + ↑(xs.length+1) = i+1+↑xs.length by omega]
    exact BI.sep_left_comm.to_eq

end TypedPlace
end Svr.Logic
