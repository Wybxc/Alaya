import Svr.Logic.Borrow.Protocol

/-! A site includes the complete reference and permission state. Joins can
share a site only when these agree, including initialization. -/
namespace Svr.VC
open Svr.Semantics Svr.Logic LifetimeLogic

structure Site where
  control : Control
  live : Permissions
  deriving DecidableEq, Lean.ToExpr

def entry (b : Body) : Site := ⟨b.entry, roots b⟩

/-- Permission replay consumes the physical trace and the caller's NLL
notices. Allocation and initialization are checked during fetch. -/
def replayEvents (ps : Permissions) : Notices → Except String Permissions
  | [] => .ok ps
  | e :: es => do
    let next ← replay ps (operations ps e)
    replayEvents next es

theorem replayEvents_sound {ps qs : Permissions} {es : Notices}
    (ok : replayEvents ps es = .ok qs) : Permits ps es qs := by
  induction es generalizing ps with
  | nil => cases ok; exact .nil _
  | cons e es ih =>
    cases h : replay ps (operations ps e) with
    | error => simp [replayEvents, h, Bind.bind, Except.bind] at ok
    | ok rs =>
      exact .cons (replay_sound h) (ih (by
        simpa only [replayEvents, h, Bind.bind, Except.bind] using ok))

def arrive (loans : Svr.Spec.Schedule) (f : Permissions) (e : Edge) : Except String Site := do
  return ⟨e.target, ← replayEvents f (requests loans e.events)⟩

theorem arrive_sound {loans : Svr.Spec.Schedule} {f : Permissions} {e : Edge} {site : Site}
    (h : arrive loans f e = .ok site) :
    e.target = site.control ∧ Permits f (requests loans e.events) site.live := by
  cases more : replayEvents f (requests loans e.events) with
  | error => simp [arrive, more, Bind.bind, Except.bind] at h
  | ok g =>
    simp [arrive, more, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    subst site
    exact ⟨rfl, replayEvents_sound more⟩

end Svr.VC
