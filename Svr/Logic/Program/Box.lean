import Svr.Logic.Program.Assertion

/-! Creating a box produces an allocation ticket and the initialized
pointee. The continuation is parametric in the actual fresh address.
Dropping the box consumes those two claims at the same address. -/
namespace Svr.Logic.Spatial
open Svr.Semantics Svr.Rust Svr.Spec Memory Noel Ghost Jingle.Std LifetimeLogic
open scoped Noel.Logic

def blockCells {A : Type} (b : BI A) (cells : Cells A) (ty : ScalarType) (key z : Int) :=
  Alaya.BI.sep b (cells (.allocation ty) key 0) (cells (.member 0 ty) key z)

def offered {A : Type} (b : BI A) (cells : Cells A) (ty : ScalarType) (z key : Int) :=
  Alaya.BI.sep b (Alaya.BI.emptyFact b
    ((ScalarType.address false).lo ≤ key ∧ key ≤ (ScalarType.address false).hi))
    (blockCells b cells ty key z)

variable [m : Model]

theorem blockCells_eq (bases : Fields) (ty : ScalarType) (key z : Int) {x : HeapSlot}
    (loc : Radium.Handle.location key = x.loc) (layout : x.layout = ty.layout.physical) :
    blockCells inferInstance (cells bases) ty key z =
      Memory.owns resources (x.piece (HeapStep.scalar ty z)) := by
  rw [blockOwn]
  simp only [blockCells,Alaya.BI.sep,cells,CellPath.project,Int.natCast_zero,Radium.Loc.shift,Int.add_zero,loc,
    HeapSlot.loc,ite_true,TypedPlace.cell_eq]
  simp only [HeapSlot.data,HeapSlot.region,layout]
  rfl

namespace Executes
variable {loans : Schedule} {i : Image} {c : Control} {ps qs : Permissions}
  {s : Values} {P : SpatialProp} {K : Values → SpatialProp} {bases : Fields}
  {es : Events} {e : Edge} {scope : Scope} {fee : HeapEffect}
  {ty : ScalarType} {value : Scalar}

theorem allocate {dst : Nat} {next : Int → SpatialProp}
    (p : TypedStatement loans i c ps (.allocate dst ty value e) es qs)
    (bound : ty.lo ≤ value.eval s ∧ value.eval s ≤ ty.hi)
    (after : ∀ key, Continues loans i qs e bases
      (patch i.body.fields.length s (List.range' dst 1) [key]) (next key) K scope fee) :
    Executes loans i c ps bases s
      (Alaya.BI.saved inferInstance (offered inferInstance (cells bases) ty (value.eval s)) next)
      K scope (fee.spend (Radium.Heap.LayoutCost ty.layout.physical)) := by
  intro f h k gs hold roots types room limit saved protectedFields extra start stack E Φ stage ok kont
  obtain ⟨used,write,init,native,valid,pos⟩ := p.checked
  have read := hold.known.eval (e := value) (fun j hj => used j hj)
  obtain ⟨length,decode⟩ := Memory.roundtrip native bound
  have space := room.space
  rw [HeapEffect.spend_units] at space
  obtain ⟨x,t,layout,created,made⟩ := HeapSlot.create
    (space.mono (m := Radium.Heap.LayoutCost ty.layout.physical) (by omega)) valid length pos
  rw [← layout] at room
  obtain ⟨finite,budget⟩ := room.create made
  have small : x.base < Radium.Handle.radix := by
    have last := made.fresh.limit
    change x.base + (x.layout.size : Int) < 18446744073709551615 at last
    unfold Radium.Handle.radix; omega
  let addr : HeapAddress := ⟨x.id,x.base,made.fresh.positive,small,finite⟩
  have fits := addr.fits false
  have preserved : PreservesFields f.fields h t := fun _ _ _ live => made.fresh.frame live
  obtain ⟨u,store,ready,keep,shape⟩ := (preserved.restore hold).store write
    ⟨[addr.key],rfl,fits.1,fits.2,trivial⟩ init
  change storeFields t ((f.fields.drop dst).take 1) [Radium.Handle.observe x.loc] = some u at store
  obtain ⟨_,more,go⟩ := after addr.key
  have step : Step ⟨running i c f k,h⟩ (es ++ e.events) ⟨running i e.target f k,u⟩ :=
    p.actual hold (by simp [Semantics.advance,read,bound,guard,created,store,running,follow])
  have auth := Authorized.localStep (i := i) (gs := gs) (k := k)
    (t := u) (d := e.target) (p.permit more hold)
  have frozen : PreservesFields saved h u := PreservesFields.trans
    (fun _ _ _ live => made.fresh.frame live) (.of_keeps keep protectedFields.apart)
  have accept : HeapStep.scalar ty (value.eval s) (ty.encode (value.eval s)) := ⟨native,decode⟩
  have active := shape_active shape
  refine authorizedStep step auth (fun _ => Piece.valid_single.mp)
    (HeapStep.create made accept protectedFields hold.ready keep active) _ ?_
  intro child earlier
  rw [← HeapStep.group,← blockCells_eq bases ty addr.key _ addr.location layout]
  have give : blockCells inferInstance (cells bases) ty addr.key (value.eval s) ⊢ₙ
      offered inferInstance (cells bases) ty (value.eval s) addr.key :=
    Complete.trans BI.emp_sep.mpr (BI.sep_mono_left (Alaya.BI.emptyIntro inferInstance _ fits))
  refine Complete.trans (BI.sep_mono_right (Complete.trans BI.sep_assoc.mpr
    (BI.sep_mono_left (Complete.trans (BI.sep_mono_left give)
      (Alaya.BI.resume _ next addr.key)))))
    (go f u k gs ready roots types (budget.change shape) limit saved
      (protectedFields.advance frozen) extra E Φ child ⟨stage,ok,earlier⟩ ?_)
  intro r v trace completed keeps bounded retained ptr
  have effect := Completed.create (Completed.before completed shape) made
  rw [layout] at effect
  exact Complete.trans (kont r v (.cons step auth trace) effect (frozen.trans keeps)
    bounded retained ptr) (Stage.down earlier)

theorem release {z : Int} {nullable : Bool} (p : TypedStatement loans i c ps (.release nullable ty value e) es qs)
    (positive : 0 < value.eval s)
    (after : Continues loans i qs e bases s P K scope fee) :
    Executes loans i c ps bases s (blockCells inferInstance (cells bases) ty (value.eval s) z ∗ₙ P)
      K scope (fee.spend 0) := by
  intro f h k gs hold roots types room limit saved protectedFields extra start stack E Φ stage ok kont
  obtain ⟨used,same⟩ := p.checked
  have read := hold.known.eval (e := value) (fun j hj => used j hj)
  let key := value.eval s
  let x : HeapSlot := ⟨(key / Radium.Handle.radix).toNat,key % Radium.Handle.radix,ty.layout.physical⟩
  have loc : Radium.Handle.location (value.eval s) = x.loc := by
    rw [Radium.Handle.location,ite_eq_right (Int.ne_of_gt positive)]; rfl
  rw [blockCells_eq _ _ _ _ loc rfl,BI.sep_assoc.to_eq,HeapStep.group]
  refine BI.pure_elim _ (Complete.trans Jingle.BI.sep_elim_left
    (Complete.trans Jingle.BI.sep_elim_left (HeapStep.inspect limit h x _))) ?_
  intro owned
  obtain ⟨v,live,_⟩ := owned.1
  obtain ⟨t,freed,gone⟩ := live.release
  have kept := owned.keeps gone
  have ready := (kept.subset protectedFields.visible).restore (hold.same same)
  have frozen := kept.subset protectedFields.saved
  obtain ⟨_,more,go⟩ := after
  have step : Step ⟨running i c f k,h⟩ (es ++ e.events) ⟨running i e.target f k,t⟩ :=
    p.actual hold (by
      change h.free .heap x.loc ty.layout.physical = some t at freed
      simp [Semantics.advance,read,Int.ne_of_gt positive,loc,freed,running,follow])
  have auth := Authorized.localStep (i := i) (gs := gs) (k := k)
    (t := t) (d := e.target) (p.permit more hold)
  have pin : ∀ w, Piece.Valid w (HeapStep.claim limit h x (HeapStep.scalar ty z)) → w = h :=
    fun _ ok => Piece.valid_single.mp (Piece.valid_join.mp ok).1
  refine authorizedStep step auth pin
    (HeapStep.release owned gone) _ ?_
  intro child earlier
  refine go f t k gs ready roots types (room.release gone) limit saved
    (protectedFields.advance frozen) extra E Φ child ⟨stage,ok,earlier⟩ ?_
  intro r u trace completed keeps bounded retained ptr
  exact Complete.trans (kont r u (.cons step auth trace) (Completed.release completed gone)
    (frozen.trans keeps) bounded retained ptr) (Stage.down earlier)

end Executes
run_meta Alaya.Language.audit [``Executes.allocate, ``Executes.release]
end Svr.Logic.Spatial
