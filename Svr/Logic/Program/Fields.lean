import Svr.Logic.Program.General
import Svr.Logic.Program.Provides

/-! A checked fixed-field body can be called from a general BI proof.
The caller keeps its additional resources throughout execution. The
callee receives only its typed ABI fields and the mathematical clauses. -/
namespace Svr.Logic.Spatial
open Svr.Semantics Svr.Spec Memory Noel Ghost Jingle.Std
open scoped Noel.Logic

def Conditions.fields {A : Type} (b : BI A) (api : PublicSpec) : Conditions A :=
  ⟨fun _ s => Alaya.BI.emptyFact b (api.inputClaims s),
   fun _ s r => Alaya.BI.emptyFact b (api.outputClaims s r)⟩

variable [m : Model]

/-- The execution token pins the current heap. Shrinking the guard to
assets which actually hold in this heap preserves every possible frame. -/
private theorem guardChange {F G : Footprint} {h : Radium.Heap} {gs : Accounts}
    (admit : ∀ a, F a → a.holds h → G a) :
    owns F h gs ⊢ₙ BasicUpdate.upd (owns G h gs) := by
  have change : Changes (executing h F) (executing h G) := by
    rintro rest ⟨t,valid⟩
    obtain ⟨pin,good,free⟩ := Piece.valid_join.mp valid
    have eq : t = h := Piece.valid_single.mp pin
    subst t
    refine ⟨h,Piece.valid_join.mpr ⟨Piece.valid_single.mpr rfl,good,?_⟩⟩
    intro c hc
    have ok := Piece.single_allows.mp (free c hc)
    apply Piece.single_allows.mpr
    cases c with
    | authority => trivial
    | stack => exact False.elim ok
    | asset a => exact admit a ok (good.2 _ hc)
  exact Complete.trans (BI.sep_mono_left (own_update heapName change)) BasicUpdate.frame_right

omit m in
private theorem actualFrame {f limit : Frame} {saved h} (stack : Suspended f limit saved h) :
    Framed (fun a => outside limit h a ∧ a.holds h) h f := by
  refine ⟨fun _ ha => ha.2,fun _ ha => ha.1.2.smaller stack.visible,?_⟩
  exact fun _ ha => ha.1.1.later stack.below

theorem Conditions.ofFields {image : Image} {api : PublicSpec}
    (provider : Provides image api) :
    Conditions.Checked image (Conditions.fields inferInstance api) api.mode := by
  obtain ⟨loans,valid,init,body⟩ := provider.entry
  refine ⟨provider.checked,loans,valid,init,.stable,HeapEffect.refl _,?_⟩
  intro a accepted bases f h k gs hold _ _ room limit saved stack extra start accounts E Φ stage ok kont
  refine Complete.trans BI.sep_left_comm.mp ?_
  refine Alaya.BI.emptyElim inferInstance (api.inputClaims a.input) _ _ fun input => ?_
  have pre : api.contract.pre a.input :=
    ⟨by rw [← provider.signature]; exact accepted.1,
     by rw [← provider.signature]; exact accepted.2.1,input⟩
  have execute := body a.input pre f h k gs _ hold room.room (actualFrame stack)
  refine before (Complete.trans (BI.sep_mono_left
    (guardChange (fun a free live => And.intro free live))) BasicUpdate.frame_right) ?_
  refine execute.run E Φ extra stage ok ?_
  rintro ⟨cfg,t⟩ hs ⟨r,eq,same,out,ptr,post⟩ trace
  change cfg = _ at eq
  subst cfg hs
  have kept : PreservesFields saved h t :=
    fun x hx _ live => out.kept (stack.older x hx) live (fun y hy => stack.apart y hy x hx)
  have obs : Observed image.body.cfg.signature r.observation := by
    rw [provider.signature]
    exact ⟨post.1,post.2.1,post.2.2.1⟩
  refine before (Complete.trans (BI.sep_mono_left
    (guardChange (G := outside limit t) (fun _ ha _ =>
      ⟨(ha.1.1.close f.first).change out.restored,ha.1.2⟩))) BasicUpdate.frame_right) ?_
  exact Complete.trans (BI.sep_mono_right (Complete.trans BI.emp_sep.mpr
    (BI.sep_mono_left (Alaya.BI.emptyIntro inferInstance _ post.2.2.2))))
    (kont r t trace (Completed.of_eq out.restored (by simp [HeapEffect.stable,HeapEffect.known])) kept obs out.retained ptr)

run_meta Alaya.Language.audit [``Conditions.ofFields]
end Svr.Logic.Spatial
