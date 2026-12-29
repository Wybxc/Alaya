import Svr.Validation.Limits.Public

/-! The client links this checked public module. The Rust implementation,
its private IR and its proof module are absent from the import graph. -/
namespace LimitExports
open Svr.Limits
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def header := include_str "public/api.json"

run_meta do
  let _ ← checkedExports header
    (include_str "public/program.json")
    (include_str "public/evidence.json")

run_meta Alaya.Language.audit [``Checked.maximum, ``Checked.through]

end LimitExports
