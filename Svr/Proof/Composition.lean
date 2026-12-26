import Alaya.Program.Composition
import Svr.Proof.Sequence
import Svr.Proof.LogicalReturn

/-! Compatibility names for the pure Alaya program interface. -/
namespace Svr.Script
export Alaya.Program (asFact asExistential fact_equivalence existential_equivalence bindAt
  wp_bindAt wp_cut mandatory replace replace_under wp_mono inline no_choice_leak)
end Svr.Script
