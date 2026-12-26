import Alaya.Program.Plan
import Alaya.Program.Block

/-! Compatibility import for clients of the original example.
Use `Alaya.Program` for the full pure program interface. -/
namespace Alaya.Examples
export Alaya.Program (Plan Block)

namespace Plan
export Alaya.Program.Plan (need refine Covered sound sound_judgment rec recOn casesOn below
  brecOn ctorElim ctorElimType ctorIdx noConfusion noConfusionType)
end Plan

namespace Block
export Alaya.Program.Block (skip haveFact call seq split choose ret obligations reconstruct returns
  establishes rec recOn casesOn below brecOn ctorElim ctorElimType ctorIdx noConfusion
  noConfusionType)
end Block

end Alaya.Examples
