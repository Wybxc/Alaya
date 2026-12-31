import Svr.Verification.Check
import Svr.DependencyAudit

/-! Reuse each client with the closure bodies linked by rustc identity. -/
namespace CaptureChecks
open Svr.Semantics Svr.Logic
set_option maxHeartbeats 180000000
set_option maxRecDepth 20000

namespace Clients
#svr_clients "../../../examples/target/alaya/clients/captures/example.json"
end Clients

#svr_link "../../../examples/target/alaya/contracts/captures/example.json" using CaptureChecks.Clients

#guard checked.«captures::shift».run 240 (ofFields [11,42]) == .returned (ofFields [11,42])
example : checked.«captures::until_stop».spec.mode = Svr.Spec.Correctness.partial := rfl
example : checked.«captures::until_stop::{closure#0}».spec.mode = Svr.Spec.Correctness.partial := rfl
#guard checked.«captures::until_stop».run 240 (ofFields [11,42,1]) == .returned (ofFields [11,42])
#guard checked.«captures::until_stop».run 240 (ofFields [11,0,1]) == .timeout
#guard checked.«captures::until_stop».run 240 (ofFields [11,42,0]) == .timeout
#guard checked.«captures::below».run 140 (ofFields [7,9]) == .returned (ofFields [0])
#guard checked.«captures::below».run 140 (ofFields [7,3]) == .returned (ofFields [1])

private def once : Option (Int × Nat) := do
  let (.returned r,t) := checked.«captures::consume».image.runIn 240 .empty [] (ofFields [17]) | none
  return (r 0,t.blocks.countP (·.contents.isSome))

#guard once == some (17,0)

theorem updated (s r : Values) (post : checked.«captures::shift».spec.contract.post s r) :
    r 0 = s 0 ∧ r 1 = s 1 := by
  have h := post.2.2.2
  simp [checked.«captures::shift».spec,Svr.Spec.PublicSpec.clauses,
    Svr.Rust.Scalar.eval,Svr.Rust.Op.apply,bit,get_snapshot] at h
  exact h

-- The callable has no authored contract. Its verified result and
-- final capture equations remain available to runs that return.
theorem on_return (s r : Values)
    (post : checked.«captures::until_stop::{closure#0}».spec.contract.post s r) :
    r 0 = s 0 ∧ r 1 = s 1 := by
  have h := post.2.2.2
  simp [checked.«captures::until_stop::{closure#0}».spec, Svr.Spec.PublicSpec.clauses,
    Svr.Rust.Scalar.eval, Svr.Rust.Op.apply, bit, get_snapshot] at h
  exact h

run_meta do
  Svr.DependencyAudit.check [``checked.«captures::until_stop».runSafe]
    [``Clients.checked.«captures::until_stop».cfg, ``TypedStatement.call,
     ``checked.«captures::until_stop::{closure#0}».provides,
     ``Svr.VC.Proves.loop, ``Spatial.Scope.coinduct] [``Spatial.Total.result]
  Svr.DependencyAudit.check [``checked.«captures::shift».total]
    [``Clients.checked.«captures::shift».cfg, ``TypedStatement.call,
     ``checked.«captures::shift::{closure#0}».provides] []
  Svr.DependencyAudit.check [``checked.«captures::consume».spatial]
    [``Spatial.Executes.allocate, ``Spatial.Executes.release,
     ``checked.«captures::consume::{closure#0}».provides] []
  Alaya.Language.audit [``on_return, ``checked.«captures::until_stop».runSafe, ``updated, ``checked.«captures::shift».total,
    ``checked.«captures::below».total, ``checked.«captures::consume».spatial]

end CaptureChecks
