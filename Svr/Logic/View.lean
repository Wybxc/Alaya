import Svr.Logic.Returned
import Svr.Spec.ReturnedView

namespace Svr.Logic.Spatial
open Noel Jingle.Std
open scoped Noel.Logic
open Svr.Spec Svr.Link

/-- The physical result of the function fixes the index before the client
chooses a write. Its full owner is returned only by the release step. -/
def HasView (image : Svr.Semantics.Image) (ty : Svr.Rust.Range) (policy : Selection)
    (s r : Values) : Prop :=
  ∃ i : Nat, i < 2 ∧ r 0 = i ∧ policy.accepts s i ∧
    ∀ z : Int, ty.lo ≤ z ∧ z ≤ ty.hi →
      let result := [s 0, s 1].set i z
      result[i]? = some z ∧
      (∀ j, j ≠ i → result[j]? = [s 0, s 1][j]?) ∧
      ∀ [_m : Model] (k : Region) (E : CoPset) (F : SpatialProp),
        post (port k image s) r ∗ₙ F ⊢ₙ twp world E (.write k ⟨i,ty⟩ z) (fun _ =>
          twp world E (.release k ⟨i,ty⟩) (fun observed =>
            (Connectives.pure (observed 0 = z) ∗ₙ returned k result) ∗ₙ F))

theorem hasView {image : Svr.Semantics.Image} {ty : Svr.Rust.Range} {holder : Nat}
    {policy : Selection} {s r : Values} (abi : image.body.cfg.layout = pairLayout ty holder)
    (view : ReturnedView policy s r) : HasView image ty policy s r := by
  obtain ⟨i, bound, selected, permitted⟩ := view.chosen
  refine ⟨i, bound, selected, permitted, ?_⟩
  intro z fits result
  refine ⟨by simp [result, bound], ?_, ?_⟩
  · intro j ne
    simp [result, Ne.symm ne]
  intro m k E F
  have ready : post (port k image s) r = loan k [s 0, s 1] ⟨i,ty⟩ := by
    have eq : i = 0 ∨ i = 1 := by omega
    rcases eq with rfl | rfl <;>
      simp [port, abi, post, Port.after, selected, view.1, view.2.1, pairLayout, loan,
        Rust.Layout.resultWidth, Rust.Layout.tail, List.range_succ]
  rw [ready]
  exact writeRelease k [s 0, s 1] ⟨i, ty⟩ bound z fits F

theorem returnedView {image : Svr.Semantics.Image} {ty : Svr.Rust.Range} {holder : Nat}
    {policy : Selection} (p : Provides image (selector ty holder policy))
    (s : Values) (pre : (selector ty holder policy).contract.pre s) :
    ∃ r, Execution image s r ∧ HasView image ty policy s r := by
  obtain ⟨r, run, post⟩ := p.execute s pre
  exact ⟨r, run, hasView p.layout post.2⟩

run_meta Alaya.Language.audit [``hasView, ``returnedView, ``maximal]

end Svr.Logic.Spatial
