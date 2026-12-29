import Svr.Logic.Typing.Ownership
import LifetimeLogic.Noel.Borrow

/-! Focusing a field splits off a genuine spatial resource. The remaining
fields supply a restoration wand for any admissible final observation. -/
namespace Svr.Logic.Memory
open Svr.Semantics Noel Ghost Connectives
open scoped Noel.Logic

variable {xs : Fields} {vs : List Int} {i : Nat} {x : Field} {v : Int}

private theorem extract (atField : xs[i]? = some x) (read : vs[i]? = some v) :
    ∃ rest, Piece.fields xs vs = (Piece.cell x v).join rest ∧
      ∀ z, (Piece.cell x z).join rest = Piece.fields xs (vs.set i z) := by
  induction i generalizing xs vs with
  | zero =>
    cases xs <;> cases vs <;> simp at atField read
    subst x v
    exact ⟨_,rfl,fun _ => rfl⟩
  | succ j ih =>
    cases xs with
    | nil => simp at atField
    | cons y ys =>
      cases vs with
      | nil => simp at read
      | cons u us =>
        obtain ⟨rest,split,close⟩ := ih (xs := ys) (vs := us) atField read
        have swap (z : Int) : (Piece.cell x z).join ((Piece.cell y u).join rest) =
            (Piece.cell y u).join ((Piece.cell x z).join rest) := by
          rw [← Piece.join_assoc,Piece.join_comm (Piece.cell x z),Piece.join_assoc]
        refine ⟨(Piece.cell y u).join rest,?_,?_⟩
        · rw [swap,Piece.fields,split]
        · intro z
          rw [swap,close]; rfl

variable {σ : Signature} [InG σ HeapRole Piece]

theorem lend (atField : xs[i]? = some x) (read : vs[i]? = some v) :
    fields σ xs vs ⊢ₙ LifetimeLogic.Borrow.during emp (field σ x)
      (fun z => fields σ xs (vs.set i z)) v := by
  obtain ⟨rest,split,close⟩ := extract atField read
  refine LifetimeLogic.Borrow.lend (S := owns σ rest) ?_ ?_
  · rw [fields,field,owns_join,split]
  · intro z
    rw [BI.emp_sep.to_eq,field,fields,owns_join,Piece.join_comm,close]

end Svr.Logic.Memory
