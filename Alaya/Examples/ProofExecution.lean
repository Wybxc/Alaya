import Alaya.Examples.ProofLanguage
import Alaya.Program.Execution

/-! Compatibility names for the original execution semantics. -/
namespace Alaya.Examples.Block
export Alaya.Program.Block (Outcome Run total accepts Safe safe_of_obligations obligations_of_safe weakest)

namespace Run
export Alaya.Program.Block.Run (skip ret haveOk haveFail callOk callFail seqNext seqReturn seqFail
  yes no choose empty rec recOn casesOn below brecOn)
end Run

namespace Outcome
export Alaya.Program.Block.Outcome (next returned failed rec recOn casesOn ctorElim ctorElimType
  ctorIdx noConfusion noConfusionType)
end Outcome

end Alaya.Examples.Block
