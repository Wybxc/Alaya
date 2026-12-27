import LimitExports
import Svr.Link.Consumer
import Alaya.Language.Permissions
import Svr.DependencyAudit

/-! This artifact depends on the checked public interface and the local
client, including its root dispatch. It never imports the provider. -/
namespace LimitClient

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def source := include_str "../examples/limit-client/src/consumer.rs"
def dispatch := include_str "../examples/limit-client/src/lib.rs"

run_meta do
  let _ ← Svr.Limits.clientWP (include_str "proofs/limits/public/api.json")
    (include_str "proofs/limits/client/program.json")
    (include_str "proofs/limits/client/evidence.json")
    source dispatch

run_meta do
  let _ ← Svr.Limits.closedWP (include_str "proofs/limits/public/api.json")
    (include_str "proofs/limits/direct/program.json")
    (include_str "proofs/limits/direct/proof.rs")
    source dispatch

open Svr.Limits

-- This call has no premise jobs. A site policy must still authorize it.
-- Test the three consumers of the fixed IR separately.
run_meta do
  let .ok (h, version) := fromPublic LimitExports.header | throwError "invalid public interface"
  let i := consumer h
  let p :: _ := (← Alaya.Language.readBook (include_str "proofs/limits/direct/program.json")).programs
    | throwError "expected direct client"
  let .invoke s n c hint tail := p.code | throwError "expected a public call"
  let bad := {p with code := .invoke s n c {hint with usingOnly := some []} tail}
  let .error planner := Alaya.Language.plan i bad | throwError "planner ignored using()"
  let .error source := Alaya.Language.Intent.schedule (Alaya.Language.Intent.registry i bad) bad
    | throwError "source accounting ignored using()"
  let .error trace := Svr.Link.Trace.generalize i (runtimeLaws version) bad Client.code.trace (.var 0)
    | throwError "runtime continuation ignored using()"
  unless planner == "permission: public call limits::maximum is not allowed" &&
      trace == planner && source == "intent: public call limits::maximum is not allowed" do
    throwError "unexpected permission failure {planner}, {source}, {trace}"

-- Logical existence needs a total contract. The continuation is checked
-- for arbitrary results, without invoking that existence theorem.
run_meta do
  Svr.DependencyAudit.check [``Consuming.three]
    [``LimitExports.Checked.maximum, ``LimitExports.Checked.through] []
  Svr.DependencyAudit.check [``ClientWP]
    [``Universal, ``LimitExports.Checked.through, ``Client.combined]
    [``Consuming.three, ``LimitExports.Checked.maximum]
  Svr.DependencyAudit.check [``Explicit.Consuming.three]
    [``LimitExports.Checked.maximum, ``LimitExports.Checked.through] [``Consuming.three]
  Svr.DependencyAudit.check [``Explicit.ClientWP]
    [``Explicit.Universal, ``LimitExports.Checked.through, ``Client.combined]
    [``ClientWP, ``Consuming.three, ``Explicit.Consuming.three, ``LimitExports.Checked.maximum]

#print axioms Svr.Limits.Explicit.ClientWP
#print axioms Svr.Limits.ClientWP

end LimitClient
