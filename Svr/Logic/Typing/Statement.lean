import Svr.Logic.Borrow.Protocol
import Svr.Logic.Derived.Primitive

/-! One checked instruction determines the access trace and the updated
permission ledger. Local preservation is independent of the postcondition,
the choice of partial or total correctness, and any user assertions. -/
namespace Svr.Logic
open Svr.Semantics Svr.Rust Svr.Spec Memory LifetimeLogic

variable {loans : Schedule} {i : Image} {c : Control} {ps qs : Permissions} {s : Values}

/-- Physically fetched code and the permission proof for its events. -/
structure TypedStatement (loans : Schedule) (i : Image) (c : Control) (ps : Permissions)
    (a : Action) (es : Events) (qs : Permissions) : Prop where
  covers : Covers loans i.body c ps
  fetched : fetch i.body c = .ok (a,es)
  permits : Permits ps (auditStep loans c.pc es) qs
  checked : Checked i.body c a

variable {a : Action} {es : Events} {e : Edge}

theorem TypedStatement.actual (p : TypedStatement loans i c ps a es qs)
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
        Holds i.body f t e.target z ∧ Keeps h t f.fields ∧ Shape t = Shape h

theorem TypedStatement.permit (p : TypedStatement loans i c ps a es qs)
    {rs : Permissions} (more : Permits qs (requests loans e.events) rs)
    {f h} (hold : Holds i.body f h c s) :
    AtPoint loans i.body c h f ps (es ++ e.events) rs := by
  refine p.covers.atPoint ?_ hold
  rw [auditStep_append]
  exact p.permits.append more


theorem TypedStatement.moveJump (p : TypedStatement loans i c ps (.jump e) es qs) :
    Moves i c s es (.jump e) e s :=
  fun _ h _ hold => ⟨h,rfl,hold.same p.checked,Keeps.refl _ _,rfl⟩

theorem TypedStatement.moveClear {base width} (p : TypedStatement loans i c ps (.clear base width e) es qs)
    : Moves i c s es (.clear base width e) e s := by
  intro f h k hold
  obtain ⟨t,write,rest⟩ := hold.clear p.checked
  exact ⟨t,by simp [advance,write],rest⟩

theorem TypedStatement.moveAssign {base ts rhs} (p : TypedStatement loans i c ps (.assign base ts rhs e) es qs)
    (ok : fits (values s (exactFields rhs)) 0 ts)
    : Moves i c s es (.assign base ts rhs e) e (patch i.body.fields.length s (List.range' base ts.length) (values s (exactFields rhs)).data) := by
  intro f h k hold
  obtain ⟨t,write,rest⟩ := hold.assign p.checked ok
  obtain ⟨r,eval,store⟩ := Option.bind_eq_some_iff.mp write
  exact ⟨t,by simp [advance,eval,store], rest⟩

/-- Both stores are internal to the same machine step. The atomic update
uses the physical instruction shared with the concurrent boundary. The
second store delivers its result to the thread's destination. -/
theorem TypedStatement.moveRmw {op base ty arg dest}
    (p : TypedStatement loans i c ps (.rmw op base ty arg dest e) es qs)
    (ok : rmwSafe ty (s base) (arg.eval s)) :
    Moves i c s es (.rmw op base ty arg dest e) e
      (rmwState i.body.fields.length s op base ty arg dest) := by
  intro f h k hold
  obtain ⟨used,init,supported,src,dst,_,after⟩ := p.checked
  have val := Knows.eval hold.known (e := arg) (fun j hj => used j hj)
  obtain ⟨x,atX,read⟩ := Knows.field hold.known init
  have one : (f.fields.drop base).take 1 = [x] := by
    obtain ⟨inFrame,rfl⟩ := List.getElem?_eq_some_iff.mp atX
    rw [List.drop_eq_getElem_cons inFrame]
    rfl
  have tag : x.type = ty := by
    have types := src.2
    rw [← hold.types, ← List.map_drop, ← List.map_take] at types
    change ((f.fields.drop base).take 1).map Field.type = [ty] at types
    simpa only [one,List.map_cons,List.map_nil,List.cons.injEq,and_true] using types
  let next := op.next ty (s base) (arg.eval s)
  have valid := op.fits supported (s base) ok.2
  let update : TypedValue [ty] := ⟨[next],rfl,valid.1,valid.2,trivial⟩
  obtain ⟨t,write,mid,kept,shape⟩ := hold.store (e := ⟨c,[]⟩) src update
    (fun _ h => Or.inl h)
  change storeFields h ((f.fields.drop base).take 1) [next] = some t at write
  rw [one] at write
  have put : x.store h next = some t := by
    simpa [storeFields] using write
  have step : op.run x (arg.eval s) h = some (s base,t) := by
    apply Rmw.run_of _ _ read
    · rw [tag]; exact put
    · rw [tag]; exact supported
    · rw [tag]; exact ok.2
  let result : TypedValue [ty] := ⟨[s base],rfl,ok.1.1,ok.1.2,trivial⟩
  obtain ⟨u,save,rest,kept',shape'⟩ := mid.store dst result after
  change storeFields t ((f.fields.drop dest).take 1) [s base] = some u at save
  exact ⟨u,by simp [advance,val,atX,step,save],rest,
    fun a apart => kept' (kept a apart) apart,shape'.trans shape⟩

theorem TypedStatement.moveNone {key ty}
    (p : TypedStatement loans i c ps (.release true ty key e) es qs) (absent : key.eval s = 0) :
    Moves i c s es (.release true ty key e) e s := by
  intro f h k hold
  have read := Knows.eval hold.known (e := key) (fun i hi => p.checked.1 i hi)
  exact ⟨h,by simp [advance,read,absent],hold.same p.checked.2,Keeps.refl _ _,rfl⟩

theorem TypedStatement.moveGuard {test} (p : TypedStatement loans i c ps (.guard test e) es qs)
    (ok : test.eval s = 1)
    : Moves i c s es (.guard test e) e s := by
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

theorem TypedStatement.moveSwitch {test cases other} (p : TypedStatement loans i c ps (.switch test cases other) es qs)
    (choice : Semantics.select (test.eval s) cases (some other) = some e)
    : Moves i c s es (.switch test cases other) e s := by
  intro f h k hold
  have read := Knows.eval hold.known (e := test) (fun i hi => p.checked.1 i hi)
  exact ⟨h,by simp [advance,read,choice],hold.same (p.checked.2 _ (chosen choice)),Keeps.refl _ _,rfl⟩

end Svr.Logic
