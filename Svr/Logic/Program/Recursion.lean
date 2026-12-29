import Svr.Logic.Program.Call
import Svr.Logic.Program.Spec

/-! Total correctness for control flow with cycles. A back edge or
recursive call consumes an induction hypothesis at a strictly smaller
index. There is no execution fuel in the logic. The stack reservation is
independent of the termination measure. -/
namespace Svr.Logic
open Svr.Semantics Svr.Spec Spatial Memory LifetimeLogic

variable {α : Type} {smaller : α → α → Prop} {i : Image} {s : Values}
  {K : Values → Prop} {n m : Nat}

/-- An iteration may finish or restore a spatial invariant at a smaller
index. Each fragment retains the same frame and the audit of its steps. -/
theorem Spatial.Triple.loop {F : Footprint} {Q : Outcome} (wf : WellFounded smaller)
    (inv : α → Outcome)
    (body : ∀ a c gs, inv a c gs →
      Triple F c gs (fun d hs => Q d hs ∨ ∃ b, smaller b a ∧ inv b d hs)) :
    ∀ a c gs, inv a c gs → Triple F c gs Q := by
  intro a
  induction a using wf.induction with
  | h a ih =>
    intro c gs valid
    refine (body a c gs valid).bind ?_
    rintro d hs (done | ⟨b,lt,next⟩)
    · exact .done done
    · exact ih b lt d hs next

/-- The observation, permission graph and control point may all vary
with the invariant index. This includes loops with multiple headers. -/
theorem StmtWP.loop {loans : Schedule} (wf : WellFounded smaller)
    (inv : α → Control → Permissions → Values → Prop)
    (body : ∀ a c ps x, inv a c ps x →
      (∀ b, smaller b a → ∀ d qs y, inv b d qs y → StmtWP loans i d qs y K n) →
      StmtWP loans i c ps x K n) :
    ∀ a c ps x, inv a c ps x → StmtWP loans i c ps x K n := by
  intro a
  induction a using wf.induction with
  | h a ih => exact fun c ps x ok => body a c ps x ok ih

theorem Invoke.weaken (p : Invoke i s K n) (extra : n ≤ m) : Invoke i s K m :=
  fun h xs k gs F args space => p h xs k gs F args (space.mono extra)

/-- A mutually recursive family of calls. The induction hypothesis is
an open invocation under an arbitrary caller stack and frame. It may be
used at a call site through `Instruction.call`, never at the same rank. -/
theorem Invoke.recursive (wf : WellFounded smaller) (fn : α → Image)
    (input : α → Values) (pre : α → Prop) (post : α → Values → Prop)
    (budget : α → Nat)
    (body : ∀ a, pre a →
      (∀ b, smaller b a → pre b → Invoke (fn b) (input b) (post b) (budget b)) →
      Invoke (fn a) (input a) (post a) (budget a)) :
    ∀ a, pre a → Invoke (fn a) (input a) (post a) (budget a) := by
  intro a
  induction a using wf.induction with
  | h a ih => exact fun ok => body a ok ih

/-- The same induction is available to clients using arbitrary Noel
assertions. Each smaller call has its own precondition and postcondition. -/
theorem Spatial.Satisfies.recursive [Model] (wf : WellFounded smaller)
    (fn : α → Image) (spec : α → FunctionSpec)
    (body : ∀ a, (∀ b, smaller b a → Satisfies (fn b) (spec b)) → Satisfies (fn a) (spec a)) :
    ∀ a, Satisfies (fn a) (spec a) :=
  fun a => wf.induction a body

end Svr.Logic
