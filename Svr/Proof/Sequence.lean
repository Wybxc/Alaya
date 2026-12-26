import Alaya.Program.Sequence
import Svr.Proof.Program

/-! Compatibility names for the pure Alaya program interface. -/
namespace Svr.Script
export Alaya.Program (plug plug_obligations bind wp_bind bad_fallthrough early_return)
end Svr.Script
