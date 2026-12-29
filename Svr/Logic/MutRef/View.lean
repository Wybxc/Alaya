import Svr.Logic.MutRef.Rules
import Svr.Spec.ReturnedView

namespace Svr.Logic.Spatial
open Svr.Semantics.Boundary
open Noel Jingle.Std
open scoped Noel.Logic
open Svr.Spec Svr.Link

/-- The physical result fixes an index before the client chooses a write.
The owner contains the callee's actual writeback, including mutations made
before it returned the reference. Release hands back the updated owner. -/
def HasView (image : Svr.Semantics.Image) (ty : Svr.Rust.Range) (s r : Values) : Prop :=
  let cells := ownerCells image.body.cfg.layout r
  ∃ i : Nat, i < cells.length ∧ r 0 = i ∧
    ∀ z : Int, ty.lo ≤ z ∧ z ≤ ty.hi →
      let result := cells.set i z
      result[i]? = some z ∧
      (∀ j, j ≠ i → result[j]? = cells[j]?) ∧
      ∀ [_m : Model] (k : Allocation) (E : CoPset) (F : SpatialProp),
        post (port k image s) r ∗ₙ F ⊢ₙ twp world E (.write k ⟨i,ty⟩ z) (fun _ =>
          twp world E (.release k ⟨i,ty⟩) (fun observed =>
            (Connectives.pure (observed 0 = z) ∗ₙ returned k ty result) ∗ₙ F))

theorem hasView {image : Svr.Semantics.Image} {ty : Svr.Rust.Range} {s r : Values}
    (abi : ReturnedView image.body.cfg.layout ty)
    (output : Svr.Semantics.fits r 0 image.body.cfg.layout.outputs) : HasView image ty s r := by
  obtain ⟨i, bound, selected⟩ := abi.chosen output
  refine ⟨i, bound, selected, ?_⟩
  intro z fits result
  refine ⟨by simp [result, bound], ?_, ?_⟩
  · intro j ne
    simp [result, Ne.symm ne]
  intro m k E F
  have typed := abi.typed output
  obtain ⟨loaned, root, _, layout, native⟩ := abi
  have width : image.body.cfg.layout.resultWidth = 1 := by
    simp [Svr.Rust.Layout.resultWidth, layout]
  have index : i < image.body.cfg.layout.tail.length := by simpa [ownerCells] using bound
  have slot : image.body.cfg.layout.outputs[1 + i]? = some ty := by
    rw [layout, Nat.add_comm]
    simp [index]
  have ready : post (port k image s) r =
      loan k (ownerCells image.body.cfg.layout r) ⟨i,ty⟩ := by
    have uniform := Svr.Semantics.packFields_uniform ty (ownerCells image.body.cfg.layout r)
    simp only [ownerCells, List.length_map, List.length_range] at uniform
    simp [port, root, post, Port.after, width, selected, loaned, slot, loan, ownerCells,
      show image.body.cfg.layout.outputs.drop 1 = List.replicate image.body.cfg.layout.tail.length ty
        by rw [layout]; rfl, uniform]
  rw [ready]
  exact writeRelease k _ ⟨i, ty⟩ bound native typed z fits F

theorem returnedView {image : Svr.Semantics.Image} {api : PublicSpec} {ty : Svr.Rust.Range}
    (p : Provides image api) (abi : ReturnedView api.layout ty)
    (s : Values) (pre : api.contract.pre s) :
    ∃ r, Execution image s r ∧ api.contract.post s r ∧ HasView image ty s r := by
  obtain ⟨r, run, correct⟩ := p.execute s pre
  exact ⟨r, run, correct, hasView (by rw [p.layout]; exact abi)
    (by rw [p.layout]; exact correct.1)⟩

run_meta Alaya.Language.audit [``hasView, ``returnedView]

end Svr.Logic.Spatial
