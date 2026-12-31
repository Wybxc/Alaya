import Svr.Logic.Typing.Statement
import Svr.Logic.Borrow.Execution

/-! The static part of a program point consists of the control, bindings,
initialization and active permissions. Logical observations, the actual
frame and assertion resources are supplied at use time. -/
namespace Svr.Logic
open Svr.Semantics Svr.Rust Svr.Spec LifetimeLogic Memory

structure TypingContext where
  control : Control
  live : Permissions
  deriving DecidableEq, Lean.ToExpr

def TypingContext.location (ctx : TypingContext) (b : Body) (p : Place) :
    Except String LocationType :=
  LocationType.ofLocated ctx.control ctx.live <$>
    resolve b ctx.control.storage ctx.control.refs p

/-- This judgment covers an actual transition, including the effects of
the chosen outgoing edge. Both postcondition calculi use this same rule. -/
def TypedStep (loans : Schedule) (i : Image) (before : TypingContext) (s : Values)
    (events : Events) (after : TypingContext) (z : Values) : Prop :=
  ∀ f h k gs, Holds i.body f h before.control s →
    ∃ t, let src := Machine.mk (running i before.control f k) h
         let dst := Machine.mk (running i after.control f k) t
         Step src events dst ∧
         Authorized src (⟨loans,before.live⟩ :: gs) events dst (⟨loans,after.live⟩ :: gs) ∧
         Holds i.body f t after.control z ∧ Keeps h t f.fields ∧ t.active = h.active

variable {loans : Schedule} {i : Image} {s z : Values}

theorem TypedStatement.preserve {c ps a es qs rs e}
    (p : TypedStatement loans i c ps a es qs) (move : Moves i c s es a e z)
    (more : Permits qs (requests loans e.events) rs) :
    TypedStep loans i ⟨c,ps⟩ s (es ++ e.events) ⟨e.target,rs⟩ z := by
  intro f h k gs hold
  obtain ⟨t,step,rest⟩ := move f h k hold
  exact ⟨t,p.actual hold step,.localStep (p.permit more hold),rest⟩

/-- Finite fragments never manufacture fuel for a loop. The event list
retains even a step with no accesses, so a nonempty prefix is explicit. -/
inductive TypedBlock (loans : Schedule) (i : Image) :
    TypingContext → Values → List Events → TypingContext → Values → Prop where
  | nil (ctx s) : TypedBlock loans i ctx s [] ctx s
  | cons {fromCtx toCtx last s u z es rest} :
      TypedStep loans i fromCtx s es toCtx u → TypedBlock loans i toCtx u rest last z →
      TypedBlock loans i fromCtx s (es :: rest) last z

namespace TypedBlock
variable {a b d : TypingContext} {u : Values} {xs ys : List Events}

theorem append (left : TypedBlock loans i a s xs b u) (right : TypedBlock loans i b u ys d z) :
    TypedBlock loans i a s (xs ++ ys) d z := by
  induction left with
  | nil => exact right
  | cons step _ ih => exact .cons step (ih right)

theorem execute (block : TypedBlock loans i a s xs b z) {f h}
    (hold : Holds i.body f h a.control s) (k : Stack) (gs : Accounts) :
    ∃ t, Audited ⟨running i a.control f k,h⟩ (⟨loans,a.live⟩ :: gs)
        ⟨running i b.control f k,t⟩ (⟨loans,b.live⟩ :: gs) ∧
      Holds i.body f t b.control z ∧ Keeps h t f.fields ∧ t.active = h.active := by
  induction block generalizing h with
  | nil => exact ⟨h,.refl _ _,hold,Keeps.refl _ _,rfl⟩
  | cons step _ ih =>
    obtain ⟨t,actual,auth,ready,kept,stable⟩ := step f h k gs hold
    obtain ⟨v,path,final,unchanged,same⟩ := ih ready
    exact ⟨v,.cons actual auth path,final,
      fun atH apart => unchanged (kept atH apart) apart,same.trans stable⟩

end TypedBlock
end Svr.Logic
