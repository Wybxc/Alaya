import Svr.Verification.Check
import Svr.DependencyAudit

/-! Test recursive code from a public build, including call sites in
both directions and a nonrecursive client of the resulting provider. -/
namespace RecursiveChecks
open Svr.Semantics
set_option maxHeartbeats 200000000
set_option maxRecDepth 24000

namespace Clients
#svr_clients "../../../examples/target/alaya/clients/recursion/example.json"
end Clients

#svr_link "../../../examples/target/alaya/contracts/recursion/example.json" using RecursiveChecks.Clients

#guard checked.«recursion::add_units».run 1000 (ofFields [8,7]) == .returned (ofFields [15])
#guard checked.«recursion::lower».run 1000 (ofFields [5]) == .returned (ofFields [2])
#guard checked.«recursion::upper».run 1000 (ofFields [5]) == .returned (ofFields [3])
#guard checked.«recursion::upper».run 0 (ofFields [5]) == .timeout

#guard checked.«recursion::advance».run 1000 (ofFields [2^64-3,2^64-1]) ==
  .returned (ofFields [2^64-1])
#guard checked.«recursion::units».run 1000 (ofFields [2,3]) == .returned (ofFields [7])

#guard checked.«recursion::fusions».run 1000 (ofFields [7,4]) == .returned (ofFields [9])

run_meta do
  Svr.DependencyAudit.check [``checked.«recursion::fusions».total]
    [``checked.«recursion::fusions».ranked, ``checked.«recursion::fusions».bounded,
     ``Svr.Link.Recursive.provide] []
  for name in [``checked.«recursion::lower».total, ``checked.«recursion::upper».implements] do
    Svr.DependencyAudit.check [name]
      [``Svr.Link.Recursive.provide, ``Svr.Link.Recursive.ready,
       ``checked.«recursion::lower».ranked, ``checked.«recursion::upper».ranked,
       ``checked.«recursion::lower».bounded, ``checked.«recursion::upper».bounded,
       ``Svr.Logic.TypedStatement.call] [``checked.«recursion::add_units».ranked]
  Svr.DependencyAudit.check [``checked.«recursion::split_maximum».total]
    [``Clients.checked.«recursion::split_maximum».cfg, ``Svr.Verification.reuseCFG,
     ``checked.«recursion::upper».provides] []
  Alaya.Language.audit [``checked.«recursion::add_units».runSafe, ``checked.«recursion::add_units».total,
    ``checked.«recursion::upper».total, ``checked.«recursion::split_maximum».total,
    ``checked.«recursion::advance».total, ``checked.«recursion::units».total,
    ``checked.«recursion::fusions».total]

end RecursiveChecks
