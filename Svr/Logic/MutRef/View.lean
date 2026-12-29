import Svr.Logic.MutRef.Rules
import Svr.Spec.ReturnedView

namespace Svr.Logic.Spatial
open Svr.Semantics.Boundary
open Noel Jingle.Std
open scoped Noel.Logic
open Svr.Spec Svr.Link

/-- A returned reference owns the current contents of the selected field.
The physical postcondition gives the same loan in every compatible world. -/
structure SelectedField (image : Svr.Semantics.Image) (ty : Svr.Rust.Range)
    (s r : Values) (cells : List Int) (i : Nat) : Prop where
  bound : i < cells.length
  target : r 0 = i
  native : ty.Representable
  typed : ∀ z ∈ cells, ty.word.contains z = true
  ready : ∀ [_m : Model] (k : Allocation), post (port k image s) r = loan k cells ⟨i,ty⟩

/-- The physical result fixes an index before the client chooses how to
use the reference. The cells include mutations made before the return. -/
def HasView (image : Svr.Semantics.Image) (ty : Svr.Rust.Range) (s r : Values) : Prop :=
  ∃ i, SelectedField image ty s r (ownerCells image.body.cfg.layout r) i

namespace SelectedField
variable {image : Svr.Semantics.Image} {ty : Svr.Rust.Range}
  {s r : Values} {cells : List Int} {i : Nat}

theorem updated (h : SelectedField image ty s r cells i) (z : Int) :
    (cells.set i z)[i]? = some z ∧ ∀ j, j ≠ i → (cells.set i z)[j]? = cells[j]? := by
  refine ⟨by simp [h.bound], ?_⟩
  intro j ne
  simp [Ne.symm ne]

theorem read [Model] (h : SelectedField image ty s r cells i) {z : Int}
    (atIndex : cells[i]? = some z) (k : Allocation) (E : CoPset) :
    post (port k image s) r ⊢ₙ twp world E (.read k ⟨i,ty⟩) (fun observed =>
      Connectives.pure (observed 0 = z) ∗ₙ post (port k image s) r) := by
  rw [h.ready k]
  exact Svr.Logic.Spatial.read k cells ⟨i,ty⟩ h.typed atIndex

theorem release [Model] (h : SelectedField image ty s r cells i) (k : Allocation) (E : CoPset) :
    post (port k image s) r ⊢ₙ twp world E (.release k ⟨i,ty⟩) (fun observed =>
      Connectives.pure (observed = readField cells i) ∗ₙ returned k ty cells) := by
  rw [h.ready k]
  exact Svr.Logic.Spatial.release k cells ⟨i,ty⟩ h.bound h.typed

theorem writeRelease [Model] (h : SelectedField image ty s r cells i) (z : Int)
    (fits : ty.lo ≤ z ∧ z ≤ ty.hi) (k : Allocation) (E : CoPset) (F : SpatialProp) :
    post (port k image s) r ∗ₙ F ⊢ₙ twp world E (.write k ⟨i,ty⟩ z) (fun _ =>
      twp world E (.release k ⟨i,ty⟩) (fun observed =>
        (Connectives.pure (observed 0 = z) ∗ₙ returned k ty (cells.set i z)) ∗ₙ F)) := by
  rw [h.ready k]
  exact Svr.Logic.Spatial.writeRelease k cells ⟨i,ty⟩ h.bound h.native h.typed z fits F

theorem modifyRelease [Model] (h : SelectedField image ty s r cells i) {old : Int}
    (atIndex : cells[i]? = some old) (change : Int → Int)
    (fits : ty.lo ≤ change old ∧ change old ≤ ty.hi)
    (k : Allocation) (E : CoPset) (F : SpatialProp) :
    post (port k image s) r ∗ₙ F ⊢ₙ twp world E (.read k ⟨i,ty⟩) (fun before =>
      twp world E (.write k ⟨i,ty⟩ (change (before 0))) (fun _ =>
        twp world E (.release k ⟨i,ty⟩) (fun observed =>
          (Connectives.pure (observed 0 = change old) ∗ₙ returned k ty (cells.set i (change old))) ∗ₙ F))) := by
  rw [h.ready k]
  exact readModifyRelease k cells ⟨i,ty⟩ h.native h.typed atIndex change fits F

end SelectedField

theorem hasView {image : Svr.Semantics.Image} {ty : Svr.Rust.Range} {s r : Values}
    (abi : ReturnedView image.body.cfg.layout ty)
    (output : Svr.Semantics.fits r 0 image.body.cfg.layout.outputs) : HasView image ty s r := by
  obtain ⟨i, bound, selected⟩ := abi.chosen output
  have typed := abi.typed output
  obtain ⟨loaned, root, _, layout, native⟩ := abi
  refine ⟨i, bound, selected, native, typed, ?_⟩
  intro m k
  have width : image.body.cfg.layout.resultWidth = 1 := by
    simp [Svr.Rust.Layout.resultWidth, layout]
  have index : i < image.body.cfg.layout.tail.length := by simpa [ownerCells] using bound
  have slot : image.body.cfg.layout.outputs[1 + i]? = some ty := by
    rw [layout, Nat.add_comm]
    simp [index]
  have uniform := Svr.Semantics.packFields_uniform ty (ownerCells image.body.cfg.layout r)
  simp only [ownerCells, List.length_map, List.length_range] at uniform
  simp [port, root, post, Port.after, width, selected, loaned, slot, loan, ownerCells,
    show image.body.cfg.layout.outputs.drop 1 = List.replicate image.body.cfg.layout.tail.length ty
      by rw [layout]; rfl, uniform]

theorem returnedView {image : Svr.Semantics.Image} {api : PublicSpec} {ty : Svr.Rust.Range}
    (p : Provides image api) (abi : ReturnedView api.layout ty)
    (s : Values) (pre : api.contract.pre s) :
    ∃ r, Execution image s r ∧ api.contract.post s r ∧ HasView image ty s r := by
  obtain ⟨r, run, correct⟩ := p.execute s pre
  exact ⟨r, run, correct, hasView (by rw [p.layout]; exact abi)
    (by rw [p.layout]; exact correct.1)⟩

run_meta Alaya.Language.audit [``hasView, ``returnedView, ``SelectedField.updated,
  ``SelectedField.read, ``SelectedField.release, ``SelectedField.writeRelease, ``SelectedField.modifyRelease]

end Svr.Logic.Spatial
