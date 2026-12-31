import Svr.Logic.Program.Assertion
import Alaya.Language.Audit

/-! Indexed loads and stores using ownership of an entire allocation.
The machine instruction and its checked index are shared with single-cell
access. The spatial continuation receives the updated initialized prefix. -/
namespace Svr.Logic.Spatial
open Svr.Semantics Svr.Rust Svr.Spec Memory Noel Ghost Jingle.Std LifetimeLogic
open scoped Noel.Logic

def retainedPrefix (keep : Bool) (before : List Int) (v : Int) (tail : List Int) :=
  if keep then before ++ v :: tail else before

namespace Executes

variable [Model] {loans : Schedule} {i : Image} {c : Control} {ps qs : Permissions}
  {s : Values} {P : SpatialProp} {K : Values → SpatialProp} {bases : Fields}
  {es : Events} {e : Edge} {scope : Scope} {fee : HeapEffect}
  {key capacity : Int} {before tail : List Int}

theorem loadBuffer {dst : Nat} {src : Index} {v : Int} {keep : Bool}
    (p : TypedStatement loans i c ps (.loadIndex dst src e) es qs)
    (valid : 0 ≤ src.index.eval s ∧ src.index.eval s < src.length.eval s)
    (path : src.path s = .buffer key src.element)
    (offset : src.index.eval s = before.length)
    (next : src.element.lo ≤ v ∧ v ≤ src.element.hi → Continues loans i qs e bases
      (patch i.body.fields.length s (List.range' dst 1) [v]) P K scope fee) :
    Executes loans i c ps bases s
      (cells bases (.array src.element (before ++ v :: tail)) key capacity ∗ₙ
        (cells bases (.array src.element (retainedPrefix keep before v tail)) key capacity -∗ₙ
          (Connectives.pure (src.element.lo ≤ v ∧ v ≤ src.element.hi) →ₙ P))) K scope fee := by
  intro f h k gs hold roots types room limit saved protectedFields extra start stack E Φ stage ok kont
  obtain ⟨used,_,write,init⟩ := p.checked
  let x := Buffer.atKey src.element key capacity
  simp only [cells,CellPath.project,BI.sep_assoc.to_eq]
  rw [HeapStep.group]
  refine BI.pure_elim _ (Complete.trans Jingle.BI.sep_elim_left
    (Complete.trans Jingle.BI.sep_elim_left (HeapStep.inspect limit h x _))) ?_
  intro owned
  obtain ⟨bytes,live,layout,contents⟩ := owned.1
  have loc := Indexed.resolve (x := Buffer.slot x src.element before.length)
    (src := src) hold used (by rw [path,offset,CellPath.project,layout.location]; rfl) rfl valid
  obtain ⟨read,bound⟩ := Buffer.read layout.layout live contents
  have accept : Buffer.payload src.element key capacity (retainedPrefix keep before v tail) bytes := by
    refine ⟨layout,?_⟩
    cases keep
    · exact contents.forget
    · exact contents
  have fit : fits (ofFields [v]) 0 [src.element] := ⟨bound.1,bound.2,trivial⟩
  obtain ⟨t,store,ready,kept,shape⟩ := hold.store write ⟨[v],rfl,fit⟩ init
  change storeFields h ((f.fields.drop dst).take 1) [v] = some t at store
  obtain ⟨_,more,go⟩ := next bound
  have step : Step ⟨running i c f k,h⟩ (es ++ e.events) ⟨running i e.target f k,t⟩ :=
    p.actual hold (by simp [Semantics.advance,x,loc,read,store,running,follow])
  have auth := Authorized.localStep (i := i) (gs := gs) (k := k)
    (t := t) (d := e.target) (p.permit more hold)
  have frozen := PreservesFields.of_keeps kept protectedFields.apart
  refine authorizedStep step auth HeapStep.pinned
    (HeapStep.observe owned live accept protectedFields kept (shape_active shape)) _ ?_
  intro child earlier
  rw [← HeapStep.group]
  refine Complete.trans (BI.sep_mono_right (Complete.trans BI.sep_assoc.mpr
    (BI.sep_mono_left (Complete.trans BI.wand_elim_right (BI.pure_imp_elim bound)))))
    (go f t k gs ready roots types (room.change shape) limit saved
      (protectedFields.advance frozen) extra E Φ child ⟨stage,ok,earlier⟩ ?_)
  intro r u trace active keeps bounded retained ptr
  exact Complete.trans (kont r u (.cons step auth trace) (Completed.before active shape)
    (frozen.trans keeps) bounded retained ptr) (Stage.down earlier)

theorem storeBuffer {dst : Index} {value : Scalar}
    (p : TypedStatement loans i c ps (.storeIndex dst value e) es qs)
    (valid : 0 ≤ dst.index.eval s ∧ dst.index.eval s < dst.length.eval s)
    (path : dst.path s = .buffer key dst.element)
    (offset : dst.index.eval s = before.length) (space : dst.index.eval s < capacity)
    (fits : dst.element.lo ≤ value.eval s ∧ value.eval s ≤ dst.element.hi)
    (after : Continues loans i qs e bases s P K scope fee) :
    Executes loans i c ps bases s
      (cells bases (.array dst.element (before ++ tail)) key capacity ∗ₙ
        (cells bases (.array dst.element (before ++ value.eval s :: tail.tail)) key capacity -∗ₙ P))
      K scope fee := by
  intro f h k gs hold roots types room limit saved protectedFields extra start stack E Φ stage ok kont
  obtain ⟨used,_,source,same⟩ := p.checked
  let x := Buffer.atKey dst.element key capacity
  simp only [cells,CellPath.project,BI.sep_assoc.to_eq]
  rw [HeapStep.group]
  refine BI.pure_elim _ (Complete.trans Jingle.BI.sep_elim_left
    (Complete.trans Jingle.BI.sep_elim_left (HeapStep.inspect limit h x _))) ?_
  intro owned
  obtain ⟨bytes,live,layout,contents⟩ := owned.1
  have loc := Indexed.resolve (x := Buffer.slot x dst.element before.length)
    (src := dst) hold used (by rw [path,offset,CellPath.project,layout.location]; rfl) rfl valid
  have read := hold.known.eval (e := value) (fun j hj => source j hj)
  obtain ⟨t,w,written,fresh,stored,kept,shape⟩ :=
    Buffer.write layout.layout live contents (by omega) fits
  have accept : Buffer.payload dst.element key capacity (before ++ value.eval s :: tail.tail) w :=
    ⟨layout,stored⟩
  have protected' := owned.preserve kept
  have ready := (protected'.subset protectedFields.visible).restore (hold.same same)
  have frozen := protected'.subset protectedFields.saved
  obtain ⟨_,more,go⟩ := after
  have step : Step ⟨running i c f k,h⟩ (es ++ e.events) ⟨running i e.target f k,t⟩ :=
    p.actual hold (by simp [Semantics.advance,x,loc,read,written,running,follow])
  have auth := Authorized.localStep (i := i) (gs := gs) (k := k)
    (t := t) (d := e.target) (p.permit more hold)
  refine authorizedStep step auth HeapStep.pinned
    (HeapStep.update owned fresh accept kept (shape_active shape)) _ ?_
  intro child earlier
  rw [← HeapStep.group]
  refine Complete.trans (BI.sep_mono_right
    (Complete.trans BI.sep_assoc.mpr (BI.sep_mono_left BI.wand_elim_right)))
    (go f t k gs ready roots types (room.change shape) limit saved
      (protectedFields.advance frozen) extra E Φ child ⟨stage,ok,earlier⟩ ?_)
  intro r u trace active keeps bounded retained ptr
  exact Complete.trans (kont r u (.cons step auth trace) (Completed.before active shape)
    (frozen.trans keeps) bounded retained ptr) (Stage.down earlier)

end Executes
run_meta Alaya.Language.audit [``Executes.loadBuffer, ``Executes.storeBuffer]
end Svr.Logic.Spatial
