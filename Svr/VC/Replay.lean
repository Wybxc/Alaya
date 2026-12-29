import Svr.Logic.Borrow.Protocol

/-! A site includes the complete reference and permission state. Joins can
share a site only when these agree, including initialization. -/
namespace Svr.VC
open Svr.Semantics Svr.Logic LifetimeLogic

structure Frame where
  live : Permissions
  initialized : List Nat
  deriving DecidableEq, Lean.ToExpr

structure Site where
  control : Control
  frame : Frame
  deriving DecidableEq, Lean.ToExpr

def entry (b : Body) : Site :=
  ⟨b.entry, roots b, List.range b.cfg.layout.inputs.length⟩

def Frame.require (f : Frame) (base width : Nat) : Except String Unit := do
  for i in [:width] do
    unless f.initialized.contains (base+i) do throw s!"uninitialized slot {base+i}"

/-- Normalize initialization sets to make equal joins independent of the
order in which the predecessor assigned its slots. -/
private def init (size : Nat) (f : Frame) (e : Event) : Except String (List Nat) := do
  match e with
  | .access .write _ base w =>
    return (List.range size).filter fun i =>
      (base ≤ i && i < base + w) || f.initialized.contains i
  | .access _ _ base w | .reserve _ _ _ base w => f.require base w
  | .seal _ p base =>
    if p.holder.isNone then throw "raw pointer without a source loan"
    f.require base 1
  | _ => pure ()
  return f.initialized

private def replayNotices (ps : Permissions) : Notices → Except String Permissions
  | [] => .ok ps
  | e :: es => do
    let next ← replay ps (operations ps e)
    replayNotices next es

private theorem notices_sound {ps qs : Permissions} {es : Notices}
    (ok : replayNotices ps es = .ok qs) : Permits ps es qs := by
  induction es generalizing ps with
  | nil => cases ok; exact .nil _
  | cons e es ih =>
    cases h : replay ps (operations ps e) with
    | error => simp [replayNotices, h, Bind.bind, Except.bind] at ok
    | ok rs =>
      exact .cons (replay_sound h) (ih (by
        simpa only [replayNotices, h, Bind.bind, Except.bind] using ok))

private def initialization (size : Nat) (f : Frame) : Events → Except String (List Nat)
  | [] => .ok f.initialized
  | e :: es => do
    let slots ← init size f e
    initialization size {f with initialized := slots} es

def notices (loans : Svr.Spec.Schedule) (pc : Option Svr.Rust.Point) (es : Events) : Notices :=
  match pc with
  | some p => auditStep loans p es
  | none => requests loans es

/-- Physical events alone update initialization. Permission requests also
include the entry transitions selected by the caller's loan schedule. -/
def replayEvents (size : Nat) (f : Frame) (loans : Svr.Spec.Schedule)
    (pc : Option Svr.Rust.Point) (events : Events) : Except String Frame := do
  let ps ← replayNotices f.live (notices loans pc events)
  let slots ← initialization size f events
  return ⟨ps, slots⟩

theorem replayEvents_sound {size : Nat} {f g : Frame} {es : Events} {loans pc}
    (h : replayEvents size f loans pc es = .ok g) :
    Permits f.live (notices loans pc es) g.live := by
  cases checked : replayNotices f.live (notices loans pc es) with
  | error => simp [replayEvents, checked, Bind.bind, Except.bind] at h
  | ok ps =>
    cases slots : initialization size f es with
    | error => simp [replayEvents, checked, slots, Bind.bind, Except.bind] at h
    | ok is =>
      simp [replayEvents, checked, slots, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      subst g
      exact notices_sound checked

/-- A selected return edge can carry a transfer to a narrowed view. -/
def arrive (b : Body) (loans : Svr.Spec.Schedule) (f : Frame) (e : Edge) : Except String Site := do
  return ⟨e.target, ← replayEvents b.slots.length f loans none e.events⟩

theorem arrive_sound {b : Body} {loans : Svr.Spec.Schedule} {f : Frame} {e : Edge} {site : Site}
    (h : arrive b loans f e = .ok site) :
    e.target = site.control ∧ Permits f.live (requests loans e.events) site.frame.live := by
  cases more : replayEvents b.slots.length f loans none e.events with
  | error => simp [arrive, more, Bind.bind, Except.bind] at h
  | ok g =>
    simp [arrive, more, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    subst site
    exact ⟨rfl, replayEvents_sound more⟩

end Svr.VC
