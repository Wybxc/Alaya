import Svr.Logic.Program.Buffer
import Svr.Logic.Memory.Copy
import Alaya.Language.Audit

/-! A bulk copy is a physical read and write. The two allocation
tickets establish disjointness. Only the destination is updated. -/
namespace Svr.Logic.Spatial
open Svr.Semantics Svr.Rust Svr.Spec Memory Noel Ghost Jingle.Std LifetimeLogic
open scoped Noel.Logic

namespace HeapStep

/-- The second block is part of the frame of the first one. Inspect
both before the step, keeping that frame for the update. -/
theorem source [Model] (limit : Frame) (h : Radium.Heap) (gs : Accounts)
    (x y : HeapSlot) (P Q : Radium.Value → Prop) (R : SpatialProp) :
    ((Memory.owns resources (claim limit h y Q) ∗ₙ ownedAccounts resources gs) ∗ₙ
       Memory.owns resources (x.piece P) ∗ₙ R) ⊢ₙ
      Connectives.pure ((∃ v, x.Owns h v ∧ P v) ∧ x.id ≠ y.id) := by
  refine Complete.trans (BI.sep_mono Jingle.BI.sep_elim_left Jingle.BI.sep_elim_left) ?_
  rw [Memory.owns_join]
  refine Complete.trans (own_valid _ _) (BI.pure_mono ?_)
  rintro ⟨t,ok⟩
  obtain ⟨dest,src,disjoint⟩ := Piece.valid_join.mp ok
  obtain rfl := pinned _ dest
  refine ⟨HeapSlot.valid.mp src,fun eq => ?_⟩
  have ne : y.id ≠ x.id := disjoint (.asset x.ticket) (Or.inl rfl)
    (.asset y.ticket) (Or.inr (Or.inl rfl))
  exact ne eq.symm

end HeapStep

namespace Executes

variable [Model] {loans : Schedule} {i : Image} {c : Control} {ps qs : Permissions}
  {s : Values} {P : SpatialProp} {K : Values → SpatialProp} {bases : Fields}
  {es : Events} {e : Edge} {scope : Scope} {fee : HeapEffect}

theorem copyArray {src dst n : Scalar} {ty : ScalarType} {xs : List Int} {a b : Int}
    (p : TypedStatement loans i c ps (.copyArray ty src dst n e) es qs)
    (size : n.eval s = xs.length ∧ n.eval s ≤ b)
    (after : Continues loans i qs e bases s P K scope fee) :
    Executes loans i c ps bases s
      (cells bases (.array ty []) (dst.eval s) b ∗ₙ
        cells bases (.array ty xs) (src.eval s) a ∗ₙ
        ((cells bases (.array ty xs) (dst.eval s) b ∗ₙ
          cells bases (.array ty xs) (src.eval s) a) -∗ₙ P)) K scope fee := by
  intro f h k gs hold roots types room limit saved protectedFields extra start stack E Φ stage ok kont
  obtain ⟨fromField,toField,lengthField,same⟩ := p.checked
  let x := Buffer.atKey ty (src.eval s) a
  let y := Buffer.atKey ty (dst.eval s) b
  simp only [cells,CellPath.project,BI.sep_assoc.to_eq]
  rw [HeapStep.group]
  refine BI.pure_elim _ (Complete.trans Jingle.BI.sep_elim_left
    (Complete.trans Jingle.BI.sep_elim_left (HeapStep.inspect limit h y _))) ?_
  intro owned
  refine BI.pure_elim _ (HeapStep.source limit h stack x y _ _ _) ?_
  rintro ⟨⟨v,source,layout,input⟩,ne⟩
  obtain ⟨w,dest,output,_⟩ := owned.1
  have fromAddr := hold.known.eval (e := src) (fun j hj => fromField j hj)
  have toAddr := hold.known.eval (e := dst) (fun j hj => toField j hj)
  have count := hold.known.eval (e := n) (fun j hj => lengthField j hj)
  have le : xs.length ≤ b.toNat := by omega
  have fits := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ le) output.limit
  obtain ⟨t,u,written,fresh,stored,kept,shape⟩ :=
    Buffer.copy layout.layout output.layout source dest input le ne
  have accept : Buffer.payload ty (dst.eval s) b xs u := ⟨output,stored⟩
  have protected' := owned.preserve kept
  have ready := (protected'.subset protectedFields.visible).restore (hold.same same)
  have frozen := protected'.subset protectedFields.saved
  obtain ⟨_,more,go⟩ := after
  have step : Step ⟨running i c f k,h⟩ (es ++ e.events) ⟨running i e.target f k,t⟩ := by
    apply p.actual hold
    change Radium.Region.copy h x.loc y.loc ty.layout.physical xs.length = some t at written
    rw [← layout.location,← output.location] at written
    simp [Semantics.advance,fromAddr,toAddr,count,size.1,guard,fits,written,running,follow]
  have auth := Authorized.localStep (i := i) (gs := gs) (k := k)
    (t := t) (d := e.target) (p.permit more hold)
  refine authorizedStep step auth HeapStep.pinned
    (HeapStep.update owned fresh accept kept (shape_active shape)) _ ?_
  intro child earlier
  rw [← HeapStep.group]
  refine Complete.trans (BI.sep_mono_right
    (Complete.trans BI.sep_assoc.mpr
      (Complete.trans BI.sep_assoc.mpr (BI.sep_mono_left BI.wand_elim_right))))
    (go f t k gs ready roots types (room.change shape) limit saved
      (protectedFields.advance frozen) extra E Φ child ⟨stage,ok,earlier⟩ ?_)
  intro r u trace active keeps bounded retained ptr
  exact Complete.trans (kont r u (.cons step auth trace) (Completed.before active shape)
    (frozen.trans keeps) bounded retained ptr) (Stage.down earlier)

end Executes
run_meta Alaya.Language.audit [``Executes.copyArray]
end Svr.Logic.Spatial
