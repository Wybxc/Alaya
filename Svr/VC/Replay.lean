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
  | .access _ _ base w | .reserve _ _ _ base w _ => f.require base w
  | .seal _ p base =>
    if p.holder.isNone then throw "raw pointer without a source loan"
    f.require base 1
  | _ => pure ()
  return f.initialized

def replayEvents (size : Nat) (f : Frame) : Events → Except String Frame
  | [] => .ok f
  | e :: es => do
    let live ← replay f.live (operations f.live e)
    let initialized ← init size f e
    replayEvents size ⟨live, initialized⟩ es

theorem replayEvents_sound {size : Nat} {f g : Frame} {es : Events}
    (h : replayEvents size f es = .ok g) : Permits f.live es g.live := by
  induction es generalizing f with
  | nil => cases h; exact .nil _
  | cons e es ih =>
    cases check : replay f.live (operations f.live e) with
    | error => simp [replayEvents, check, Bind.bind, Except.bind] at h
    | ok ps =>
      cases initialized : init size f e with
      | error => simp [replayEvents, check, initialized, Bind.bind, Except.bind] at h
      | ok slots =>
        exact .cons (replay_sound check) (ih (f := ⟨ps,slots⟩) (by
          simpa only [replayEvents, check, initialized, Bind.bind, Except.bind] using h))

/-- A selected return edge can carry a transfer to a narrowed view. -/
def arrive (b : Body) (f : Frame) (e : Edge) : Except String Site := do
  return ⟨e.target, ← replayEvents b.slots.length f e.events⟩

theorem arrive_sound {b : Body} {f : Frame} {e : Edge} {site : Site}
    (h : arrive b f e = .ok site) :
    e.target = site.control ∧ Permits f.live e.events site.frame.live := by
  cases more : replayEvents b.slots.length f e.events with
  | error => simp [arrive, more, Bind.bind, Except.bind] at h
  | ok g =>
    simp [arrive, more, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    subst site
    exact ⟨rfl, replayEvents_sound more⟩

end Svr.VC
