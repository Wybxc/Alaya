import LimitExports
import Svr.Link.Consumer

/-! This artifact depends on the checked public interface and the local
client, including its root dispatch. It never imports the provider. -/
namespace LimitClient

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def source := include_str "crates/limit-client/src/consumer.rs"
def dispatch := include_str "crates/limit-client/src/lib.rs"

run_meta do
  let _ ← Svr.Limits.clientWP (include_str "proofs/limits/public/api.json")
    (include_str "proofs/limits/client/program.json")
    (include_str "proofs/limits/client/evidence.json")
    source dispatch

#print axioms Svr.Limits.ClientWP

end LimitClient
