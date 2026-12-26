import Alaya.Proof.Kernel.Problem
import Alaya.Reflection.Elab

/-! Derive a rule schema from the type of a Lean theorem. The elaborator
uses the verifier's native bindings. It supplies no new inference rules. -/
namespace Alaya.Proof
open Lean Elab Term Meta

elab "rule%[" lib:term "] " id:str thm:ident : term => do
  let s ← Reflection.signatureOf lib
  let name ← realizeGlobalConstNoOverloadWithInfo thm
  let decl ← getConstInfo name
  let type ← inferType (mkConst name (decl.levelParams.map fun _ => Level.zero))
  let (n, p) ← Reflection.quoteSchema s.manifest type
  if let .error e := Alaya.checkAs s n [] p .prop then
    throwErrorAt thm "invalid rule schema for {name}: {repr e}"
  return mkApp4 (mkConst ``Rule.mk) (toExpr id.getString) (toExpr n) (toExpr p) (toExpr name)

end Alaya.Proof
