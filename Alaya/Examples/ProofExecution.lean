import Alaya.Examples.ProofLanguage
import Alaya.Program.Execution

/-! Compatibility names for the original execution semantics. -/
namespace Alaya.Examples.Block
export Alaya.Program.Block (Outcome Run total accepts Safe safe_of_obligations obligations_of_safe weakest)

namespace Run
export Alaya.Program.Block.Run (skip ret haveOk haveFail callOk callFail seqNext seqReturn seqFail
  yes no choose empty)
end Run

namespace Outcome
export Alaya.Program.Block.Outcome (next returned failed)
end Outcome

end Alaya.Examples.Block
