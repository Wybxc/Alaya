import Alaya.Program.LogicalReturn
import Svr.Proof.Program

/-! Compatibility names for the pure Alaya program interface. -/
namespace Svr.Script
export Alaya.Program (theorem_iff conclude conclude_wp conclude_post conclude_returns
  conclude_fails checks_iff continuation_iff insufficient_for_runtime)
end Svr.Script
