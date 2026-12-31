import Svr.Verification.Clients
import Svr.DependencyAudit

/-! Compile the two rustc client CFGs once against a maximal returned
field. All implementation, identity and link proofs live downstream. -/
namespace BorrowClients

set_option maxHeartbeats 100000000
set_option maxRecDepth 16384

#svr_clients "../../../../examples/target/alaya/clients/borrowing/lib.json"

run_meta do
  for client in [``checked.«borrowing::client::increase_max».cfg,
      ``checked.«borrowing::scoped::bump_twice».cfg] do
    Svr.DependencyAudit.check [client]
      [``Svr.VC.certify, ``Svr.VC.Proves.row, ``Svr.VC.action_sound, ``Svr.Logic.TypedStatement.call, ``Svr.Spec.PublicSpec.clauses]
      [``Svr.Verification.reuseCFG]

end BorrowClients
