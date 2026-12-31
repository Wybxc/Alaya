import Svr.Logic.Program.Frame

/-! The call rule suspends the caller's permissions, runs the provider
under the saved continuation, and consumes the resulting loan ownership
before enabling the caller's next instruction. -/
namespace Svr.Logic
open Svr.Semantics Svr.Rust Svr.Spec Memory Spatial LifetimeLogic

theorem resume_member {r : Values} {d : Delivery} {e : Edge} (choice : continuation r d.resume = some e) :
    e ∈ continuations d.resume := by
  cases eq : d.resume with
  | direct edge =>
    rw [eq,continuation] at choice
    cases choice
    simp [continuations]
  | pointer dst cases =>
    rw [eq,continuation] at choice
    simpa [continuations] using chosen choice

theorem TypedStatement.call {scope : Scope} {loans : Schedule} {i callee : Image} {c : Control} {ps qs : Permissions}
    {slot n m : Nat} {s : Values} {K : Values → Prop} {args : List Scalar} {d : Delivery} {es : Events}
    (p : TypedStatement loans i c ps (.call slot args d) es qs)
    (flat : d.bases = [])
    (target : i.target slot = some callee) (sub : m ≤ n)
    (sig : i.body.imports[slot]? = some callee.body.cfg.signature)
    {view : Option Partition} (checked : match view with
      | none => True
      | some part => part.Fits i.body c d)
    (provider : Invoke callee (values s args) (fun r =>
      fits r 0 callee.body.cfg.signature.outputs ∧
      r.data.length = callee.body.cfg.signature.outputs.length ∧
      ∃ e, continuation r d.resume = some e ∧ Follows loans i qs e
        (resumed i.body.fields.length s d callee.body.cfg.signature.resultWidth r) K n scope) m scope.prior) :
    StmtWP loans i c ps s K n privateFrame scope := by
  intro f h k gs F a space external
  have check : CallFits i.body c callee.body.cfg.signature args d := by
    simpa only [Checked,sig] using p.checked
  obtain ⟨read,lent,fields,supplies⟩ := a.lend check
  let saved : Saved := ⟨i,f,d,c.registers,f.pointers i.body c,f.fields⟩
  let suspended := (⟨loans,qs⟩ : Account) :: gs
  let after : Values → Prop := fun r =>
    fits r 0 callee.body.cfg.signature.outputs ∧
    r.data.length = callee.body.cfg.signature.outputs.length ∧
    ∃ e, continuation r d.resume = some e ∧ Follows loans i qs e
      (resumed i.body.fields.length s d callee.body.cfg.signature.resultWidth r) K n scope
  let post := ReturnedTo callee h lent (saved :: k) suspended after
  have run : ∀ G, Intact G h → External G lent →
      Triple G ⟨running i c f k,h⟩ (⟨loans,ps⟩ :: gs) post scope := by
    intro G intact free
    obtain ⟨schedule,m,valid,acquire,begin,safe,invoke⟩ :=
      provider h lent (saved :: k) suspended G supplies (space.mono sub) intact free
    have push : Step ⟨running i c f k,h⟩ es m :=
      p.actual a (by unfold saved at begin; simp [advance,target,fields,read,flat,show chooseFields f.bases [] = some [] from rfl,begin])
    exact Triple.step push (.push (p.covers.atPoint p.permits a) valid acquire begin) safe invoke
  have call : Triple F ⟨running i c f k,h⟩ (⟨loans,ps⟩ :: gs) post scope := by
    cases view with
    | none =>
      exact run F external.intact fun x hx =>
        (external.free x hx).smaller (choose_iff.mp fields).subset
    | some part => exact Partition.frame (p := part) (d := d) checked a external fields run
  refine call.bind ?_
  rintro ⟨cfg,t⟩ hs ⟨r,eq,same,result,ptr,typed,len,e,choice,rs,more,next⟩
  change cfg = _ at eq
  subst cfg hs
  obtain ⟨u,write,hold,frame,stable⟩ := a.resume check (resume_member choice) fields result typed len
  have deliver : DeliveryFits i.body callee.body.cfg.signature d := check.2.2.2.2.2.2.2.2.1
  obtain ⟨nextRegs,route,installed⟩ := deliver.deliver a.placed a.types (choose_iff.mp fields)
    supplies.ready ptr choice
  have resume : Step ⟨.returning r (saved :: k),t⟩ e.events ⟨running i e.target f k,u⟩ := by
    simp [Step,step,saved,route,installed,write,follow,carry_eq,running]
  have protectedFrame := external.step frame stable
  refine Triple.step resume (.resume (more.observe _)) protectedFrame.intact
    ((next f u k gs F hold (space.restore stable) protectedFrame).mono ?_)
  rintro z js ⟨out,eq,same,ret,ptr,post⟩
  exact ⟨out,eq,same,ret.before frame stable,ptr,post⟩

end Svr.Logic
