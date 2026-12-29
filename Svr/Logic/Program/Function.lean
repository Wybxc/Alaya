import Svr.Logic.Program.Rules
import Svr.Logic.Return
import Svr.Spec.Public

/-! The program logic for open Rust functions. A verified instruction
consumes a fragment of code and returns control to an arbitrary stack.
Calling a function gives access only to its lent footprint. -/
namespace Svr.Logic
open Svr.Semantics Svr.Rust Svr.Spec Memory Spatial LifetimeLogic

def Returns (b : Body) (f : Frame) (h : Radium.Heap) (k : Stack) (gs : Accounts)
    (limit : Nat) (K : Values → Prop) : Outcome := fun m hs =>
  ∃ r, m.config = .returning r k ∧ hs = gs ∧ Exit b f h limit r m.heap ∧ K r

def WP (loans : Schedule) (i : Image) (c : Control) (ps : Permissions) (n : Nat)
    (s : Values) (K : Values → Prop) : Prop :=
  ∀ f h k gs, Holds i.body f h c s → Room h (n * importsCost i.targets) →
    Triple ⟨running i c f k,h⟩ (⟨loans,ps⟩ :: gs)
      (Returns i.body f h k gs (n * importsCost i.targets) K)

def Follows (loans : Schedule) (i : Image) (ps : Permissions) (n : Nat) (e : Edge)
    (s : Values) (K : Values → Prop) : Prop :=
  ∃ qs, Permits ps (requests loans e.events) qs ∧ WP loans i e.target qs n s K

def ReturnedTo (image : Image) (h : Radium.Heap) (lent : Fields)
    (k : Stack) (gs : Accounts) (K : Values → Prop) : Outcome := fun m hs =>
  ∃ r, m.config = .returning r k ∧ hs = gs ∧ Delivered image h lent r m.heap ∧ K r

/-- A spatial contract can be instantiated under any existing call
stack with any disjoint private data in the caller. -/
def Invoke (image : Image) (s : Values) (K : Values → Prop) : Prop :=
  ∀ h lent k gs, Supplies image.body.cfg.signature h lent s → Room h image.cost →
    ∃ loans m, validateSchedule image.body loans = .ok () ∧
      Trace [] (acquire image.body) (roots image.body) ∧
      start image h lent s k = some m ∧
      Triple m (⟨loans,roots image.body⟩ :: gs) (ReturnedTo image h lent k gs K)

variable {loans : Schedule} {i : Image} {c : Control} {ps qs : Permissions}
  {n m : Nat} {s : Values} {K Q : Values → Prop}

theorem Invoke.mono (p : Invoke i s K) (f : ∀ r, K r → Q r) : Invoke i s Q := by
  intro h lent k gs supplies space
  obtain ⟨schedule,x,checked,initial,begin,rule⟩ := p h lent k gs supplies space
  refine ⟨schedule,x,checked,initial,begin,rule.mono ?_⟩
  rintro t hs ⟨r,eq,same,result,post⟩
  exact ⟨r,eq,same,result,f r post⟩

theorem WP.weaken (p : WP loans i c ps n s K) (le : n ≤ m) : WP loans i c ps m s K := by
  intro f h k gs a space
  have bound := Nat.mul_le_mul_right (importsCost i.targets) le
  refine (p f h k gs a (space.mono bound)).mono ?_
  rintro _ _ ⟨r,eq,same,out,post⟩
  exact ⟨r,eq,same,out.le bound,post⟩

theorem Follows.weaken {e : Edge} (p : Follows loans i ps n e s K) (le : n ≤ m) :
    Follows loans i ps m e s K := by
  obtain ⟨qs,events,rule⟩ := p
  exact ⟨qs,events,rule.weaken le⟩

theorem WP.invoke (ok : WellFormed i.body) (pre : fits s 0 i.body.cfg.signature.inputs)
    (schedule : validateSchedule i.body loans = .ok ())
    (initial : Trace [] (acquire i.body) (roots i.body))
    (p : WP loans i i.body.entry (roots i.body) i.body.height (gather s i.body.cfg.signature.order) K) :
    Invoke i s K := by
  intro h lent k gs supplies space
  rw [cost_eq] at space
  obtain ⟨f,t,entry,ready⟩ := Memory.enter ok (space.mono (Nat.le_add_right ..)) supplies pre
  refine ⟨loans,⟨running i i.body.entry f k,t⟩,schedule,initial,by simp [start,entry],
    (p f t k gs ready.holds (space.after ready.spent)).mono ?_⟩
  rintro _ _ ⟨r,eq,same,out,post⟩
  exact ⟨r,eq,same,Entered.finish ready out,post⟩

/-- Physically fetched code and the permission proof for its events. -/
structure Instruction (loans : Schedule) (i : Image) (c : Control) (ps : Permissions)
    (a : Action) (es : Events) (qs : Permissions) : Prop where
  covers : Covers loans i.body c ps
  fetched : fetch i.body c = .ok (a,es)
  permits : Permits ps (auditStep loans c.pc es) qs
  checked : Checked i.body c a

variable {a : Action} {es : Events} {e : Edge}

theorem Instruction.actual (p : Instruction loans i c ps a es qs)
    {f h k events d} (move : advance i f h k es a = some (events,d)) :
    Step ⟨running i c f k,h⟩ events d := by
  simp [Step,step,running,guard,p.fetched,Except.toOption,move]

private theorem budget (i : Image) (n : Nat) :
    (n+1) * importsCost i.targets = importsCost i.targets + n * importsCost i.targets := by
  rw [Nat.succ_mul,Nat.add_comm]

theorem Instruction.localStep (p : Instruction loans i c ps a es qs) {z : Values}
    (move : ∀ f h k, Holds i.body f h c s →
      ∃ t, advance i f h k es a = follow es i f t k e ∧
        Holds i.body f t e.target z ∧ Keeps h t f.fields ∧ t.high = h.high)
    (after : Follows loans i qs n e z K) : WP loans i c ps (n+1) s K := by
  intro f h k gs hold space
  obtain ⟨rs,more,next⟩ := after
  obtain ⟨t,action,ready,frame,size⟩ := move f h k hold
  have combined : Permits ps (auditStep loans c.pc (es ++ e.events)) rs := by
    rw [auditStep_append]
    exact p.permits.append more
  rw [budget] at space ⊢
  have spent : t.high ≤ h.high + importsCost i.targets := by omega
  refine Triple.step (p.actual action) (.localStep (p.covers.atPoint combined hold))
    ((next f t k gs ready (space.after spent)).mono ?_)
  rintro _ _ ⟨r,eq,same,out,post⟩
  exact ⟨r,eq,same,out.before frame spent,post⟩

theorem Instruction.ret {xs : List Scalar} (p : Instruction loans i c ps (.ret xs) es qs)
    (allowed : Returned i.body.cfg.signature qs) (ok : K (values s xs)) :
    WP loans i c ps (n+1) s K := by
  intro f h k gs hold _
  obtain ⟨read,out⟩ := hold.exit (limit := (n+1)*importsCost i.targets) p.checked
  have step : Step ⟨running i c f k,h⟩ es ⟨.returning (values s xs) k,h.close f.first⟩ :=
    p.actual (by simp [advance,read])
  exact Triple.step step (.pop (p.covers.atPoint p.permits hold) allowed)
    (Triple.done ⟨_,rfl,rfl,out,ok⟩)

theorem Instruction.jump (p : Instruction loans i c ps (.jump e) es qs)
    (after : Follows loans i qs n e s K) : WP loans i c ps (n+1) s K :=
  p.localStep (fun _ h _ hold => ⟨h,rfl,hold.same p.checked,Keeps.refl _ _,rfl⟩) after

theorem Instruction.clear {base width} (p : Instruction loans i c ps (.clear base width e) es qs)
    (after : Follows loans i qs n e s K) : WP loans i c ps (n+1) s K := by
  refine p.localStep ?_ after
  intro f h k hold
  obtain ⟨t,write,rest⟩ := hold.clear p.checked
  exact ⟨t,by simp [advance,write],rest⟩

theorem Instruction.assign {base ts rhs} (p : Instruction loans i c ps (.assign base ts rhs e) es qs)
    (ok : fits (values s (exactFields rhs)) 0 ts)
    (after : Follows loans i qs n e
      (patch i.body.fields.length s (List.range' base ts.length) (values s (exactFields rhs)).data) K) :
    WP loans i c ps (n+1) s K := by
  refine p.localStep ?_ after
  intro f h k hold
  obtain ⟨t,write,rest⟩ := hold.assign p.checked ok
  obtain ⟨r,eval,store⟩ := Option.bind_eq_some_iff.mp write
  exact ⟨t,by simp [advance,eval,store], rest⟩

theorem Instruction.guard {test} (p : Instruction loans i c ps (.guard test e) es qs)
    (ok : test.eval s = 1) (after : Follows loans i qs n e s K) : WP loans i c ps (n+1) s K := by
  refine p.localStep ?_ after
  intro f h k hold
  have read := Knows.eval hold.known (e := test) (fun i hi => p.checked.1 i hi)
  exact ⟨h,by simp [advance,read,ok,_root_.guard],hold.same p.checked.2,Keeps.refl _ _,rfl⟩

theorem chosen {key : Int} {cases : List (Int × Edge)} {other : Option Edge}
    (choice : Semantics.select key cases other = some e) :
    e ∈ cases.map Prod.snd ++ other.toList := by
  induction cases with
  | nil => rw [Semantics.select] at choice; simp [choice]
  | cons pair rest ih =>
    obtain ⟨v,x⟩ := pair
    rw [Semantics.select] at choice
    split at choice
    · cases choice; simp
    · exact List.mem_cons_of_mem _ (ih choice)

theorem Instruction.switch {test cases other} (p : Instruction loans i c ps (.switch test cases other) es qs)
    (choice : Semantics.select (test.eval s) cases (some other) = some e)
    (after : Follows loans i qs n e s K) : WP loans i c ps (n+1) s K := by
  refine p.localStep ?_ after
  intro f h k hold
  have read := Knows.eval hold.known (e := test) (fun i hi => p.checked.1 i hi)
  exact ⟨h,by simp [advance,read,choice],hold.same (p.checked.2 _ (chosen choice)),Keeps.refl _ _,rfl⟩

end Svr.Logic
