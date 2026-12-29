import Alaya.Language.Linking.Provider
import Alaya.Language.Surface.Closed
import Svr.Validation.Runtime.Smart
import Svr.DependencyAudit

/-! Publish the checked Rust proof of the addition helper. The consuming
simplifier script and all of its certificates are unchanged. -/
namespace Svr.Owned.Smart
open Alaya.Examples.Expressions Alaya.Language
open Alaya.Examples.Expressions.Expr

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

run_meta do
  let result ← Alaya.Evidence.Surface.checkClosed {basis := profile}
    (include_str "../../../validation/proofs/smart_add/program.json")
    (include_str "../../../validation/proofs/smart_add/proof.rs")
    `Svr.Owned.Smart.Checked
  unless result.exports.map (·.1.id) == ["addition::value_sum"] do
    throwError "expected only the addition helper"

/-- A typed native bridge, kept separate from the verifier's rule name. -/
theorem value_sum (x y : Expr) (env : Nat → Int) :
    eval (smartAdd x y) env = Int.add (eval x env) (eval y env) :=
  Checked.value_sum x y env

def client : Basis := lawBasis.withProvider "Expr.eval_smartAdd" ``value_sum

theorem same_catalog : Codec.basis client = Codec.basis lawBasis :=
  Basis.provider_catalog _ _ _

run_meta do
  Svr.DependencyAudit.check [``value_sum]
    [``Checked.value_sum, ``Checked.value_sum.judgment, ``drop_zero, ``keep_add,
     ``Alaya.Proof.Catalog.intAddZero, ``evalConst, ``evalAdd]
    [``Alaya.Examples.Expressions.evalSmartAdd]

run_meta Alaya.Language.audit [``Checked.value_sum.complete, ``Checked.value_sum.accounted,
  ``value_sum, ``same_catalog]
#print axioms value_sum
end Svr.Owned.Smart
