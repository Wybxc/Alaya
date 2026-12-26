import Svr.Link.Public

/-! The client links this checked public module. The Rust implementation,
its private IR and its proof module are absent from the import graph. -/
namespace LimitExports
open Svr.Limits
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def header := include_str "proofs/limits/public/api.json"

run_meta do
  let _ ← checkedExports header
    (include_str "proofs/limits/public/program.json")
    (include_str "proofs/limits/public/evidence.json")

#print axioms Checked.maximum
#print axioms Checked.through

end LimitExports
