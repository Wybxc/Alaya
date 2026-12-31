import Svr.Verification.Check
import Svr.DependencyAudit

/-! Use only the interface of the indexed borrow to check its client.
Run both branches with equal initial values to detect a stale index. -/
namespace FixedArrayChecks
open Svr.Semantics Svr.Logic Svr.Rust
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

namespace Clients
#svr_clients "../../../examples/target/alaya/clients/arrays/example.json"
end Clients

#svr_link "../../../examples/target/alaya/contracts/arrays/example.json" using FixedArrayChecks.Clients

#guard checked.«arrays::at».run 160 (ofFields [7,7,0]) == .returned (ofFields [0,7,7])
#guard checked.«arrays::at».run 160 (ofFields [7,7,1]) == .returned (ofFields [1,7,7])
#guard checked.«arrays::replace».run 300 (ofFields [7,7,0,42]) == .returned (ofFields [7,42,7])
#guard checked.«arrays::replace».run 300 (ofFields [7,7,1,42]) == .returned (ofFields [7,7,42])
#guard checked.«arrays::read_or_zero».run 180 (ofFields [13,42,1]) == .returned (ofFields [42,13,42])
#guard checked.«arrays::read_or_zero».run 180 (ofFields [13,42,2]) == .returned (ofFields [0,13,42])
#guard checked.«arrays::flipped».run 140 (ofFields [1,65535]) == .returned (ofFields [65535,1])

run_meta do
  Svr.DependencyAudit.check [``checked.«arrays::replace».total]
    [``Clients.checked.«arrays::replace».cfg, ``Svr.Verification.reuseCFG,
     ``checked.«arrays::at».provides, ``TypedStatement.call] []
  Alaya.Language.audit [``checked.«arrays::replace».total,
    ``checked.«arrays::read_or_zero».implementsBytes, ``checked.«arrays::flipped».total]

end FixedArrayChecks
