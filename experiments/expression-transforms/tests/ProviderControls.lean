import Alaya.Language.Linking.Provider
import Alaya.Language.Surface.Closed
import Laws.Runtime.Smart
import Svr.DependencyAudit

/-! This fresh process deliberately lacks the verified provider. Keep
the exact program, evidence, public IDs and authorization of the runtime
proof. Fail for the right reason even though the old theorem is in scope. -/
namespace ProviderControls
open Lean Alaya.Language Laws.Runtime

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private def check (b : Basis) (out : Name) : MetaM CheckedModule :=
  Alaya.Evidence.Surface.checkClosed {basis := b}
    (include_str "../proofs/simplify_law/program.json")
    (include_str "../proofs/simplify_law/proof.rs") out

private def expect (decl : Name) (reason : String) : MetaM Unit := do
  let changed := lawBasis.withProvider "Expr.eval_smartAdd" decl
  let failure ← withoutModifyingEnv do
    try
      let _ ← check changed `ProviderControls.Replaced
      pure none
    catch e =>
      pure (some (← e.toMessageData.toString))
  let some msg := failure | throwError "unexpected success for {decl}"
  unless msg.contains reason do throwError "unexpected rejection for {decl}: {msg}"
  logInfo m!"rejected {decl}: {msg}"

run_meta do
  let required := `Transforms.Runtime.Smart.value_sum
  if (← getEnv).contains required then throwError "verified provider already imported"
  expect required "Unknown constant `Transforms.Runtime.Smart.value_sum`"
  expect ``Smart.keep_add "/ kernel: proof does not establish the original claim"
  let _ ← check lawBasis `ProviderControls.Baseline
  Svr.DependencyAudit.check [`ProviderControls.Baseline.eval_simplify]
    [``Laws.Math.Expressions.evalSmartAdd] []
  logInfo "identical consumer accepted under the baseline theorem"

end ProviderControls
