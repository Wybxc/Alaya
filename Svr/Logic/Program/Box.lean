import Svr.Logic.Program.Allocation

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
  obtain ⟨used,write,init,native,valid,pos⟩ := p.checked
  obtain ⟨length,decode⟩ := Memory.roundtrip native bound
  refine createBlock p ty.layout.physical (ty.encode (value.eval s)) (.address false)
    (fun _ => HeapStep.scalar ty (value.eval s)) _ valid length pos write init
    (fun addr => addr.fits false) (fun _ _ => ⟨native,decode⟩) ?_ ?_ after
  · intro x addr loc layout
    rw [← blockCells_eq bases ty addr.key _ (addr.location.trans loc) layout]
    exact Complete.trans BI.emp_sep.mpr
      (BI.sep_mono_left (Alaya.BI.emptyIntro inferInstance _ (addr.fits false)))
  · intro f h k ptr t u hold created store
    have read := hold.known.eval (e := value) (fun j hj => used j hj)
    exact p.actual hold (by simp [Semantics.advance,read,bound,guard,created,store,running,follow])

theorem release {z : Int} {nullable : Bool} (p : TypedStatement loans i c ps (.release nullable ty value e) es qs)
    (positive : 0 < value.eval s)
    (after : Continues loans i qs e bases s P K scope fee) :
    Executes loans i c ps bases s (blockCells inferInstance (cells bases) ty (value.eval s) z ∗ₙ P)
      K scope (fee.spend 0) := by
  obtain ⟨used,same⟩ := p.checked
  let key := value.eval s
  let x : HeapSlot := ⟨(key / Radium.Handle.radix).toNat,key % Radium.Handle.radix,ty.layout.physical⟩
  have loc : Radium.Handle.location (value.eval s) = x.loc := by
    rw [Radium.Handle.location,ite_eq_right (Int.ne_of_gt positive)]; rfl
  rw [blockCells_eq _ _ _ _ loc rfl]
  refine freeBlock p x _ same ?_ after
  intro f h k t v hold _ freed
  have read := hold.known.eval (e := value) (fun j hj => used j hj)
  change h.free .heap x.loc ty.layout.physical = some t at freed
  exact p.actual hold (by simp [Semantics.advance,read,Int.ne_of_gt positive,loc,freed,running,follow])

end Executes
run_meta Alaya.Language.audit [``Executes.allocate, ``Executes.release]
end Svr.Logic.Spatial
