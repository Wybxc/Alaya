import Svr.Logic.Program.Function

/-! The call rule suspends the caller's permissions, runs the provider
under the saved continuation, and consumes the resulting loan ownership
before enabling the caller's next instruction. -/
namespace Svr.Logic
open Svr.Semantics Svr.Rust Svr.Spec Memory Spatial LifetimeLogic

theorem resume_member {r : Values} {d : Delivery} {e : Edge} (choice : d.resume.choose r = some e) :
    e ∈ continuations d.resume := by
  cases eq : d.resume with
  | direct edge =>
    rw [eq,Resume.choose] at choice
    cases choice
    simp [continuations]
  | select cases =>
    rw [eq,Resume.choose] at choice
    simpa [continuations] using chosen choice

theorem Instruction.call {loans : Schedule} {i callee : Image} {c : Control} {ps qs : Permissions}
    {n slot : Nat} {s : Values} {K : Values → Prop} {args : List Scalar} {d : Delivery} {es : Events}
    (p : Instruction loans i c ps (.call slot args d) es qs)
    (target : i.targets[slot]? = some callee)
    (sig : i.body.imports[slot]? = some callee.body.cfg.signature)
    (provider : Invoke callee (values s args) fun r =>
      fits r 0 callee.body.cfg.signature.outputs ∧
      r.data.length = callee.body.cfg.signature.outputs.length ∧
      ∃ e, d.resume.choose r = some e ∧ Follows loans i qs n e
        (resumed i.body.fields.length s d callee.body.cfg.signature.resultWidth r) K) :
    WP loans i c ps (n+1) s K := by
  intro f h k gs a space
  have check : CallFits i.body c callee.body.cfg.signature args d := by
    simpa only [Checked,sig] using p.checked
  obtain ⟨read,lent,fields,supplies⟩ := a.lend check
  let saved : Saved := ⟨i,f,d⟩
  let suspended := (⟨loans,qs⟩ : Account) :: gs
  rw [Nat.succ_mul,Nat.add_comm] at space ⊢
  have sub := import_bound (List.mem_of_getElem? target)
  obtain ⟨schedule,m,valid,acquire,begin,invoke⟩ :=
    provider h lent (saved :: k) suspended supplies (space.mono (by omega))
  have push : Step ⟨running i c f k,h⟩ es m :=
    p.actual (by simp [advance,target,fields,read,begin,saved])
  refine Triple.step push (.push (p.covers.atPoint p.permits a) valid acquire begin)
    (invoke.bind ?_)
  rintro ⟨cfg,t⟩ hs ⟨r,eq,same,result,typed,len,e,choice,rs,more,next⟩
  change cfg = _ at eq
  subst cfg hs
  obtain ⟨u,write,hold,frame,size⟩ := a.resume check (resume_member choice) fields result typed len
  have resume : Step ⟨.returning r (saved :: k),t⟩ e.events ⟨running i e.target f k,u⟩ := by
    simp [Step,step,saved,choice,write,follow]
  have spent : u.high ≤ h.high + importsCost i.targets := by omega
  refine Triple.step resume (.resume (more.observe _))
    ((next f u k gs hold (space.after spent)).mono ?_)
  rintro z js ⟨out,eq,same,ret,post⟩
  exact ⟨out,eq,same,ret.before frame spent,post⟩

end Svr.Logic
