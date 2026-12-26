import Svr.Link.Assemble

namespace LimitProvider
open Svr.Limits

def header := include_str "proofs/limits/public/api.json"
def source := include_str "crates/limits/src/implementation.rs"
def dispatch := include_str "crates/limits/src/lib.rs"

run_meta do
  let _ ← verifyProvider header source dispatch

#print axioms Svr.Limits.VerifiedProvider

end LimitProvider
