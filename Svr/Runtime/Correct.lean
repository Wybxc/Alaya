import Svr.Proof.Surface.Module
import Svr.Runtime.Interface
import Svr.Runtime.Refinement

/-! The mathematical part of the verification is a replayed Rust proof
program. Execution refinement and the source link are separate premises. -/
namespace Svr.Owned
open Alaya.Examples.Expressions Svr.Proofs

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

run_meta do
  -- The only input to the leaf-evidence reader is canonical Rust text.
  let _ ← Svr.Evidence.Surface.checkSource {basis := Standard.profile}
    (include_str "../../fixtures/m2/law.program.json")
    (include_str "../../fixtures/m2/law.proof.rs")
    `Svr.Owned.Checked

theorem model_sound (e : Expr) (ρ : Nat → Int) : (e.simplify).eval ρ = e.eval ρ :=
  Checked.eval_simplify e ρ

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

run_meta do
  for (outer, inner) in [(``correct, ``model_sound), (``model_sound, ``Checked.eval_simplify),
      (``Checked.eval_simplify, ``Checked.eval_simplify.judgment)] do
    let .thmInfo d ← Lean.getConstInfo outer | throwError "missing theorem {outer}"
    unless d.value.getUsedConstants.contains inner do throwError "{outer} bypasses {inner}"
  if (← Lean.getEnv).contains `Svr.Owned.modelChecked then
    throwError "the upstream comparison may not be imported in the implementation proof"

run_meta Svr.audit [``Checked.eval_simplify.complete, ``model_sound, ``correct, ``total, ``deterministic, ``callable]
#print axioms Svr.Owned.correct

end Svr.Owned
