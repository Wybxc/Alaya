import Svr.Verification.Check
import Svr.DependencyAudit

/-! A by-value aggregate crosses a modular call while its sibling is
still available. Resolve the client solely from the public output. -/
namespace PartialMoveChecks
open Svr.Logic Svr.Logic.Spatial Svr.Semantics
set_option maxHeartbeats 100000000
set_option maxRecDepth 16384

namespace Clients
#svr_clients "../../../examples/target/alaya/clients/partial_move/example.json"
end Clients

#svr_link "../../../examples/target/alaya/contracts/partial_move/example.json" using PartialMoveChecks.Clients

#guard checked.«partial_move::swap».run 100 (ofFields [13,251]) == .returned (ofFields [251,13])
#guard checked.«partial_move::swap».runBytes 100 [.plain 0,.plain 255] == .returned [.plain 255,.plain 0]

theorem partialSwap : TypedFunction checked.«partial_move::swap».image .partial
    (fun [_] n => typedSpec checked.«partial_move::swap».spec n) :=
  TypedFunction.weaken checked.«partial_move::swap».spatial (.inl rfl)

run_meta do
  Svr.DependencyAudit.check [``partialSwap] [``TypedFunction.weaken, ``TypedStatement.preserve,
    ``TypedStatement.call, ``TypedRvalue.value, ``Memory.Holds.store, ``Memory.assign_exact,
    ``checked.«partial_move::pass».provides] []
  Alaya.Language.audit [``partialSwap, ``checked.«partial_move::swap».implementsBytes]

end PartialMoveChecks
