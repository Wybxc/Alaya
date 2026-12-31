import Svr.Protocol.Input

namespace Svr.Verification
open Lean Lean.Elab Svr.Protocol Svr.Spec

/-- Search for a total proof first. Discard all temporary declarations,
proof metavariables and diagnostics before trying the weaker judgment.
An explicit total request never goes through this fallback. A compiled
client imports exactly its previously established theorem. -/
def establishMode {α : Type} (f : Input.Procedure) (reuse : Option (Name × Input.Slot))
    (check : Correctness → Term.TermElabM α) : Term.TermElabM α := do
  if let some (_,api) := reuse then
    unless api.mode.covers f.requested do throwError "compiled client lacks the required total guarantee"
    return ← check api.mode
  if f.requested = .total then
    try return ← check .total
    catch e => throwError "total correctness required for {f.label}\n{e.toMessageData}"
  let saved ← Term.saveState
  try return ← check .total
  catch _ => saved.restore
  check .partial

end Svr.Verification
