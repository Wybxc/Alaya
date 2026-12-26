import Alaya.Examples.Expressions
import Alaya.Protocol.Proof
import Svr.Runtime.Interface
import Svr.Runtime.Refinement

/-! The model certificate is the pinned upstream derivation, replayed under
our own claim. The bridge to the Rust implementation is proved here. -/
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

theorem model_sound (e : Expr) (ρ : Nat → Int) : (e.simplify).eval ρ = e.eval ρ :=
  modelChecked Fin.elim0 e ρ

theorem correct : Implements source simplify spec := by
  refine ⟨⟨root_linked, linked⟩, ?_⟩
  intro e out valid normal
  obtain rfl := (runs_iff e out).mp normal
  exact ⟨valid_result valid, fun ρ => (model_sound e ρ).symm⟩

theorem total (e : Expr) : ∃ out, Runs simplify e out :=
  ⟨_, (runs_iff e _).mpr rfl⟩

theorem deterministic {e a b : Expr} (ha : Runs simplify e a) (hb : Runs simplify e b) :
    a = b := ((runs_iff _ _).mp ha).symm.trans ((runs_iff _ _).mp hb)

theorem callable : spec.Valid :=
  spec.valid_of_total correct.2 fun e _ => total e

run_meta Svr.audit [``modelChecked, ``model_sound, ``correct, ``total, ``deterministic, ``callable]
#print axioms Svr.Owned.correct

end Svr.Owned
