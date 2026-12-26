import Alaya.Examples.Expressions
import Alaya.Protocol.Proof
import Svr.Audit

/-! Independent baseline only. The implementation proof does not import
the upstream model certificate installed in this module. -/
namespace Svr.Owned
open Alaya Alaya.Proof Alaya.Examples.Expressions

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def modelClaim : Claim := {
  name := "svr.model.eval"
  target := quote%[lib] (∀ (e : Expr) (ρ : Nat → Int), (e.simplify).eval ρ = e.eval ρ)
  allowed := ["Expr.induction", "Expr.simplify_const", "Expr.simplify_var",
    "Expr.simplify_add", "Expr.eval_smartAdd", "Expr.eval_add",
    "Expr.simplify_mul", "Expr.eval_mul"]
}

run_meta do
  let .ok data := Lean.Json.parse (include_str "../../fixtures/m2/model.proof.json")
    | throwError "invalid model proof JSON"
  let .ok cert := Protocol.decodeCertificate data | throwError "invalid model derivation"
  match ← validate environment modelClaim cert `Svr.Owned.modelChecked with
  | .error e => throwError "{repr e}"
  | .ok decl => Lean.addDecl decl

theorem upstream_model_sound (e : Expr) (ρ : Nat → Int) : (e.simplify).eval ρ = e.eval ρ :=
  modelChecked Fin.elim0 e ρ

run_meta Svr.audit [``modelChecked, ``upstream_model_sound]

end Svr.Owned
