import Svr.Logic.Program.Rules
import Svr.Logic.Derived.Return
import Svr.Spec.Public

/-! The program logic for open Rust functions. A verified instruction
consumes a fragment of code and returns control to an arbitrary stack.
Calling a function gives access only to its lent footprint. -/
namespace Svr.Logic
open Svr.Semantics Svr.Rust Svr.Spec Memory Spatial LifetimeLogic

def Returns (b : Body) (f : Frame) (h : Radium.Heap) (k : Stack) (gs : Accounts)
    (K : Values → Prop) : Outcome := fun m hs =>
  ∃ r, m.config = .returning r k ∧ hs = gs ∧ Exit b f h r.observation m.heap ∧
    ReturnsValue b.cfg.signature (borrowed b f) r ∧ K r.observation

/-- A specification can name an assertion about the current frame.
    A model fixes the interpretation, including the ghost signature. -/
abbrev LocalAssertion := Frame → Footprint → Assertion

def privateFrame : LocalAssertion := fun _ F => guardAt F

/-- Derived statement judgment, in the role of Radium's `stmt_wp`.
It covers the current MIR statement or terminator through return to the
saved stack. `Triple` passes the remaining execution to the current Noel stage. -/
def StmtWP (loans : Schedule) (i : Image) (c : Control) (ps : Permissions)
    (s : Values) (K : Values → Prop) (credit : Nat := i.reserve)
    (input : LocalAssertion := privateFrame) (scope : Scope := .full .total) : Prop :=
  ∀ f h k gs F, Holds i.body f h c s → Room h credit →
    Memory.Framed F h f →
    let state : Machine := ⟨running i c f k,h⟩
    let accounts := ⟨loans,ps⟩ :: gs
    Fragment state accounts (input f F state accounts) (Returns i.body f h k gs K) (guardAt F) scope

def Follows (loans : Schedule) (i : Image) (ps : Permissions) (e : Edge)
    (s : Values) (K : Values → Prop) (credit : Nat := i.reserve)
    (scope : Scope := .full .total) : Prop :=
  ∃ qs, Permits ps (requests loans e.events) qs ∧ StmtWP loans i e.target qs s K credit privateFrame scope.prior

def ReturnedTo (image : Image) (h : Radium.Heap) (lent : Fields)
    (k : Stack) (gs : Accounts) (K : Values → Prop) : Outcome := fun m hs =>
  ∃ r, m.config = .returning r k ∧ hs = gs ∧ Delivered image h lent r.observation m.heap ∧
    ReturnsValue image.body.cfg.signature lent r ∧ K r.observation

/-- A spatial contract can be instantiated under any existing call
stack with any disjoint private data in the caller. -/
def Invoke (image : Image) (s : Values) (K : Values → Prop) (budget : Nat := image.cost)
    (scope : Scope := .full .total) : Prop :=
  ∀ h lent k gs F, Supplies image.body.cfg.signature h lent s → Room h budget →
    Intact F h → External F lent →
    ∃ loans m, validateSchedule image.body loans = .ok () ∧
      Trace [] (acquire image.body) (roots image.body) ∧
      start image h lent s k = some m ∧
      Intact F m.heap ∧ Triple F m (⟨loans,roots image.body⟩ :: gs) (ReturnedTo image h lent k gs K) scope

variable {loans : Schedule} {i : Image} {c : Control} {ps qs : Permissions}
  {s : Values} {K Q : Values → Prop} {n : Nat} {scope : Scope}

theorem StmtWP.restrict {A} {I : LocalAssertion} (p : StmtWP loans i c ps s K n I scope)
    (sub : A ≤ scope) : StmtWP loans i c ps s K n I A :=
  fun f h k gs F a b ready => (p f h k gs F a b ready).restrict sub

theorem Invoke.restrict {A} (p : Invoke i s K n scope) (sub : A ≤ scope) :
    Invoke i s K n A := by
  intro h lent k gs F supplies budget intact free
  obtain ⟨schedule,x,checked,initial,begin,safe,rule⟩ := p h lent k gs F supplies budget intact free
  exact ⟨schedule,x,checked,initial,begin,safe,rule.restrict sub⟩

theorem Invoke.mono (p : Invoke i s K n scope) (f : ∀ r, K r → Q r) : Invoke i s Q n scope := by
  intro h lent k gs F supplies budget intact free
  obtain ⟨schedule,x,checked,initial,begin,safe,rule⟩ := p h lent k gs F supplies budget intact free
  refine ⟨schedule,x,checked,initial,begin,safe,rule.mono ?_⟩
  rintro t hs ⟨r,eq,same,result,ptr,post⟩
  exact ⟨r,eq,same,result,ptr,f _ post⟩

theorem StmtWP.invoke (ok : WellFormed i.body) (pre : fits s 0 i.body.cfg.signature.inputs)
    (schedule : validateSchedule i.body loans = .ok ())
    (initial : Trace [] (acquire i.body) (roots i.body))
    (p : StmtWP loans i i.body.entry (roots i.body) (gather s i.body.cfg.signature.order) K n privateFrame scope) :
    Invoke i s K (objectCost i.body.cfg.objects + n) scope := by
  intro h lent k gs F supplies budget intact free
  obtain ⟨f,t,entry,ready⟩ := Memory.enter ok (budget.mono (Nat.le_add_right ..)) supplies pre
  refine ⟨loans,⟨running i i.body.entry f k,t⟩,schedule,initial,by simp [start,entry],
    (ready.protect intact free).intact,
    (p f t k gs F ready.holds (budget.after ready.spent) (ready.protect intact free)).mono ?_⟩
  rintro _ _ ⟨r,eq,same,out,ptr,post⟩
  exact ⟨r,eq,same,Entered.finish ready out,by rw [← ready.borrowed]; exact ptr,post⟩

/-- Physically fetched code and the permission proof for its events. -/
structure Instruction (loans : Schedule) (i : Image) (c : Control) (ps : Permissions)
    (a : Action) (es : Events) (qs : Permissions) : Prop where
  covers : Covers loans i.body c ps
  fetched : fetch i.body c = .ok (a,es)
  permits : Permits ps (auditStep loans c.pc es) qs
  checked : Checked i.body c a

variable {a : Action} {es : Events} {e : Edge}

theorem Instruction.actual (p : Instruction loans i c ps a es qs)
    {f h k events d} (hold : Holds i.body f h c s)
    (move : advance i f h k es a c (f.pointers i.body c) f.fields (f.pointers i.body) = some (events,d)) :
    Step ⟨running i c f k,h⟩ events d := by
  have ptr := hold.placed.checkPointers (c := c) hold.ready p.covers.2.2 es
  simp [Step,step,running,ptr,p.fetched,Except.toOption,carry_eq,move]

/-- A local transition keeps all non-frame bytes and all allocation
metadata. Both the scalar and spatial rules use this physical fact. -/
def Moves (i : Image) (c : Control) (s : Values) (es : Events) (a : Action)
    (e : Edge) (z : Values) : Prop :=
  ∀ f h k, Holds i.body f h c s →
      ∃ t, advance i f h k es a c (f.pointers i.body c) f.fields (f.pointers i.body) = follow es i f t k e ∧
        Holds i.body f t e.target z ∧ Keeps h t f.fields ∧ t.active = h.active

theorem Instruction.permit (p : Instruction loans i c ps a es qs)
    {rs : Permissions} (more : Permits qs (requests loans e.events) rs)
    {f h} (hold : Holds i.body f h c s) :
    AtPoint loans i.body c h f ps (es ++ e.events) rs := by
  refine p.covers.atPoint ?_ hold
  rw [auditStep_append]
  exact p.permits.append more

theorem Instruction.localStep (p : Instruction loans i c ps a es qs) {z : Values}
    (move : Moves i c s es a e z)
    (after : Follows loans i qs e z K n scope) : StmtWP loans i c ps s K n privateFrame scope := by
  intro f h k gs F hold budget external
  obtain ⟨rs,more,next⟩ := after
  obtain ⟨t,action,ready,frame,stable⟩ := move f h k hold
  have protectedFrame := external.step frame stable
  refine Triple.step (p.actual hold action) (.localStep (p.permit more hold))
    protectedFrame.intact ((next f t k gs F ready (budget.restore stable) protectedFrame).mono ?_)
  rintro _ _ ⟨r,eq,same,out,ptr,post⟩
  exact ⟨r,eq,same,out.before frame stable,ptr,post⟩

theorem Instruction.ret {xs : List Scalar} (p : Instruction loans i c ps (.ret xs) es qs)
    (allowed : Returned i.body.cfg.signature qs) (ok : K (values s xs)) :
    StmtWP loans i c ps s K n privateFrame scope := by
  intro f h k gs F hold _ external
  obtain ⟨read,ptr,out⟩ := hold.exit p.checked
  let r := output i.body.cfg.signature (f.pointers i.body c) (values s xs)
  have step : Step ⟨running i c f k,h⟩ es ⟨.returning r k,h.close f.first⟩ :=
    p.actual hold (by simp [advance,read,r])
  exact Triple.step step (.pop (p.covers.atPoint p.permits hold) allowed)
    external.close (Triple.done ⟨_,rfl,rfl,out,ptr,ok⟩)

theorem Instruction.jump (p : Instruction loans i c ps (.jump e) es qs)
    (after : Follows loans i qs e s K n scope) : StmtWP loans i c ps s K n privateFrame scope :=
  p.localStep (fun _ h _ hold => ⟨h,rfl,hold.same p.checked,Keeps.refl _ _,rfl⟩) after

theorem Instruction.moveClear {base width} (p : Instruction loans i c ps (.clear base width e) es qs)
    : Moves i c s es (.clear base width e) e s := by
  intro f h k hold
  obtain ⟨t,write,rest⟩ := hold.clear p.checked
  exact ⟨t,by simp [advance,write],rest⟩

theorem Instruction.clear {base width} (p : Instruction loans i c ps (.clear base width e) es qs)
    (after : Follows loans i qs e s K n scope) : StmtWP loans i c ps s K n privateFrame scope :=
  p.localStep (p.moveClear) after

theorem Instruction.moveAssign {base ts rhs} (p : Instruction loans i c ps (.assign base ts rhs e) es qs)
    (ok : fits (values s (exactFields rhs)) 0 ts)
    : Moves i c s es (.assign base ts rhs e) e (patch i.body.fields.length s (List.range' base ts.length) (values s (exactFields rhs)).data) := by
  intro f h k hold
  obtain ⟨t,write,rest⟩ := hold.assign p.checked ok
  obtain ⟨r,eval,store⟩ := Option.bind_eq_some_iff.mp write
  exact ⟨t,by simp [advance,eval,store], rest⟩

theorem Instruction.assign {base ts rhs} (p : Instruction loans i c ps (.assign base ts rhs e) es qs)
    (ok : fits (values s (exactFields rhs)) 0 ts)
    (after : Follows loans i qs e
      (patch i.body.fields.length s (List.range' base ts.length) (values s (exactFields rhs)).data) K n scope) :
    StmtWP loans i c ps s K n privateFrame scope :=
  p.localStep (p.moveAssign ok) after

theorem Instruction.moveGuard {test} (p : Instruction loans i c ps (.guard test e) es qs)
    (ok : test.eval s = 1)
    : Moves i c s es (.guard test e) e s := by
  intro f h k hold
  have read := Knows.eval hold.known (e := test) (fun i hi => p.checked.1 i hi)
  exact ⟨h,by simp [advance,read,ok,_root_.guard],hold.same p.checked.2,Keeps.refl _ _,rfl⟩

theorem Instruction.guard {test} (p : Instruction loans i c ps (.guard test e) es qs)
    (ok : test.eval s = 1)
    (after : Follows loans i qs e s K n scope) : StmtWP loans i c ps s K n privateFrame scope :=
  p.localStep (p.moveGuard ok) after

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

theorem Instruction.moveSwitch {test cases other} (p : Instruction loans i c ps (.switch test cases other) es qs)
    (choice : Semantics.select (test.eval s) cases (some other) = some e)
    : Moves i c s es (.switch test cases other) e s := by
  intro f h k hold
  have read := Knows.eval hold.known (e := test) (fun i hi => p.checked.1 i hi)
  exact ⟨h,by simp [advance,read,choice],hold.same (p.checked.2 _ (chosen choice)),Keeps.refl _ _,rfl⟩

theorem Instruction.switch {test cases other} (p : Instruction loans i c ps (.switch test cases other) es qs)
    (choice : Semantics.select (test.eval s) cases (some other) = some e)
    (after : Follows loans i qs e s K n scope) : StmtWP loans i c ps s K n privateFrame scope :=
  p.localStep (p.moveSwitch choice) after

end Svr.Logic
