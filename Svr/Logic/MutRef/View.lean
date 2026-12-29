import Svr.Logic.MutRef.Rules
import Svr.Spec.ReturnedView
import Svr.Logic.Program.Implementation

namespace Svr.Logic.Spatial
open Svr.Semantics.Boundary
open Svr.Semantics (Image)
open Svr.Rust (ScalarType)
open Noel Jingle.Std
open scoped Noel.Logic
open Svr.Spec

/-- A returned reference owns the actual selected field. Its identity
is fixed before the client chooses the next operation. -/
structure SelectedField (image : Image) (ty : ScalarType) (s r : Values)
    (cells : List Int) (i : Nat) : Prop where
  bound : i < cells.length
  target : r 0 = i
  native : ty.Representable
  typed : ∀ z, cells[i]? = some z → ty.word.contains z = true
  atType : image.body.cfg.signature.ownedTypes[i]? = some ty
  ready : ∀ [_m : Model] (k : Allocation), post (port k image s) r =
    loan k (port k image s).owners.fields image.body.cfg.signature.ownedTypes cells i

def HasView (image : Image) (ty : ScalarType) (s r : Values) : Prop :=
  ∃ i, SelectedField image ty s r (ownerCells image.body.cfg.signature r) i

abbrev restored [Model] (key : Allocation) (image : Image) (s : Values) (cells : List Int) :=
  returned key (port key image s).owners.fields image.body.cfg.signature.ownedTypes cells

namespace SelectedField
variable {image : Image} {ty : ScalarType} {s r : Values} {cells : List Int} {i : Nat}

theorem updated (h : SelectedField image ty s r cells i) (z : Int) :
    (cells.set i z)[i]? = some z ∧ ∀ j, j ≠ i → (cells.set i z)[j]? = cells[j]? := by
  refine ⟨by simp [h.bound], ?_⟩
  intro j ne
  simp [Ne.symm ne]

theorem read [Model] (h : SelectedField image ty s r cells i) {z : Int}
    (atIndex : cells[i]? = some z) (k : Allocation) (E : CoPset) :
    post (port k image s) r ⊢ₙ twp world E (.read k i) (fun observed =>
      Connectives.pure (Svr.Semantics.Values.get observed 0 = z) ∗ₙ post (port k image s) r) := by
  rw [h.ready k]
  exact Svr.Logic.Spatial.read atIndex

theorem release [Model] (h : SelectedField image ty s r cells i) (k : Allocation) (E : CoPset) :
    post (port k image s) r ⊢ₙ twp world E (.release k i) (fun observed =>
      Connectives.pure (observed = readField cells i) ∗ₙ restored k image s cells) := by
  rw [h.ready k]
  exact Svr.Logic.Spatial.release h.bound

theorem writeRelease [Model] (h : SelectedField image ty s r cells i) (z : Int)
    (fits : ty.lo ≤ z ∧ z ≤ ty.hi) (k : Allocation) (E : CoPset) (F : SpatialProp) :
    post (port k image s) r ∗ₙ F ⊢ₙ twp world E (.write k i z) (fun _ =>
      twp world E (.release k i) (fun observed =>
        (Connectives.pure (Svr.Semantics.Values.get observed 0 = z) ∗ₙ
          restored k image s (cells.set i z)) ∗ₙ F)) := by
  rw [h.ready k]
  exact Svr.Logic.Spatial.writeRelease h.atType h.bound z fits F

theorem modifyRelease [Model] (h : SelectedField image ty s r cells i) {old : Int}
    (atIndex : cells[i]? = some old) (change : Int → Int)
    (fits : ty.lo ≤ change old ∧ change old ≤ ty.hi)
    (k : Allocation) (E : CoPset) (F : SpatialProp) :
    post (port k image s) r ∗ₙ F ⊢ₙ twp world E (.read k i) (fun before =>
      twp world E (.write k i (change (Svr.Semantics.Values.get before 0))) (fun _ =>
        twp world E (.release k i) (fun observed =>
          (Connectives.pure (Svr.Semantics.Values.get observed 0 = change old) ∗ₙ
            restored k image s (cells.set i (change old))) ∗ₙ F))) := by
  rw [h.ready k]
  exact readModifyRelease h.atType atIndex change fits F

end SelectedField

theorem hasView {image : Image} {ty : ScalarType} {s r : Values}
    (abi : ReturnedView image.body.cfg.signature ty)
    (output : Svr.Semantics.fits r 0 image.body.cfg.signature.outputs)
    (arity : r.data.length = image.body.cfg.signature.outputs.length)
    (allowed : allowedResult image.body.cfg.signature.resultChoices (r 0)) :
    HasView image ty s r := by
  obtain ⟨i,bound,selected,atType⟩ := abi.chosen allowed
  obtain ⟨loaned,root,len,native,_⟩ := abi
  have size : i < image.body.cfg.signature.tail.length := by simpa [ownerCells] using bound
  refine ⟨i,bound,selected,native,?_,?_,?_⟩
  · intro z atIndex
    simp [ownerCells,size] at atIndex
    subst z
    apply native.encoded
    simpa using Memory.fits_iff.mp output _ _ atType
  · rw [Memory.outputs_eq,Svr.Rust.Signature.resultTypes,ite_eq_left loaned] at atType
    simpa [Nat.add_comm] using atType
  intro m k
  have width : image.body.cfg.signature.resultWidth = 1 := by
    simp [Svr.Rust.Signature.resultWidth,Svr.Rust.Signature.resultTypes,loaned]
  have cells : r.data.drop 1 = ownerCells image.body.cfg.signature r := by
    rw [len] at arity
    apply List.ext_getElem
    · simp [ownerCells,arity]
    · intro j _ hi
      simp [ownerCells,Svr.Semantics.Values.get, Nat.add_comm 1 j,
        show j+1 < r.data.length by simp [ownerCells] at hi; omega]
  simp [post,Port.retains,port,root,width,cells,pending,loaned,selected,loan]

theorem returnedView {image : Image} {api : PublicSpec} {ty : ScalarType}
    (p : Provides image api) (abi : ReturnedView api.signature ty)
    (s : Values) (pre : api.contract.pre s) :
    ∃ r, Execution image s r ∧ api.contract.post s r ∧ HasView image ty s r := by
  obtain ⟨r,run,correct⟩ := p.execute s pre
  exact ⟨r,run,correct,hasView (by rw [p.signature]; exact abi)
    (by rw [p.signature]; exact correct.1) (by rw [p.signature]; exact correct.2.1)
    (by rw [p.signature]; exact correct.2.2.1)⟩

run_meta Alaya.Language.audit [``hasView, ``returnedView, ``SelectedField.updated,
  ``SelectedField.read, ``SelectedField.release, ``SelectedField.writeRelease, ``SelectedField.modifyRelease]

end Svr.Logic.Spatial
