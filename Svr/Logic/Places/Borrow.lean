import Svr.Logic.Places.Ownership
import LifetimeLogic.Noel.Borrow

/-! Typed projections within an already open borrow. The parent can
have a different logical interpretation when returned to the lender.
The sibling stays in the continuation and keeps its original refinement. -/
namespace Svr.Logic.TypedPlace
open Noel Ghost Memory LifetimeLogic.Borrow
open scoped Noel.Logic

variable {σ : Ghost.Signature} [InG σ HeapRole Piece]
  {T U : SemanticType (iProp σ)} (p : TypedPlace T) (q : TypedPlace U)
  {parent : iProp σ} {Q : (T.product U).Refinement → iProp σ}
  {x : T.Refinement} {y : U.Refinement}

theorem focusLeft (ticket : iProp σ) :
    (p.product q).owns (x,y) ⊢ₙ during ticket p.owns (fun z => (p.product q).owns (z,y)) x := by
  refine lend (S := q.owns y) ?_ ?_
  · rw [product_owns]
  · intro z
    rw [product_owns]
    exact Complete.trans BI.sep_symm (BI.sep_mono_left Jingle.BI.sep_elim_right)

theorem focusRight (ticket : iProp σ) :
    (p.product q).owns (x,y) ⊢ₙ during ticket q.owns (fun z => (p.product q).owns (x,z)) y := by
  refine lend (S := p.owns x) ?_ ?_
  · rw [product_owns]
    exact BI.sep_symm
  · intro z
    rw [product_owns]
    exact BI.sep_mono_right Jingle.BI.sep_elim_right

theorem reborrowLeft (ticket : iProp σ) :
    during parent (p.product q).owns Q (x,y) ⊢ₙ
      during ticket p.owns (fun z => during parent (p.product q).owns Q (z,y)) x :=
  reborrowAt (fun z => (z,y)) ticket (focusLeft p q ticket)

theorem reborrowRight (ticket : iProp σ) :
    during parent (p.product q).owns Q (x,y) ⊢ₙ
      during ticket q.owns (fun z => during parent (p.product q).owns Q (x,z)) y :=
  reborrowAt (fun z => (x,z)) ticket (focusRight p q ticket)

theorem closeLeft (ticket : iProp σ) (final : T.Refinement) :
    parent ∗ₙ ticket ∗ₙ
      during ticket p.owns (fun z => during parent (p.product q).owns Q (z,y)) final
      ⊢ₙ Q (final,y) :=
  finishNested (fun z => (z,y))

end Svr.Logic.TypedPlace
