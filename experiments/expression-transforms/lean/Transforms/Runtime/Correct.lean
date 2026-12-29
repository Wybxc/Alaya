import Svr.Logic.Symbolic.Interpretation
import Alaya.Language.Surface.Closed
import Transforms.Runtime.SmartProof
import Transforms.Runtime.Interface
import Transforms.Runtime.Refinement

/-! The mathematical part of the verification is a replayed Rust proof
program. Execution refinement and the source link are separate premises. -/
namespace Transforms.Runtime
open Laws.Math.Expressions Alaya.Language

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

run_meta do
  -- The program must fix every leaf. The evidence reader independently
  -- parses canonical Rust text before the ordinary verifier runs.
  let checked ← Alaya.Evidence.Surface.checkClosed {basis := Smart.client}
    (include_str "../../../proofs/simplify_law/program.json")
    (include_str "../../../proofs/simplify_law/proof.rs")
    `Transforms.Runtime.Checked
  unless checked.exports.map (·.1.id) == ["simplification::eval_simplify"] do
    throwError "expected a single public simplifier law"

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

def semantics : Svr.Logic.Semantics Expr Expr :=
  .ofContract spec (Runs simplify) (fun x _ => total x) correct.2
    (fun _ _ _ => deterministic)

theorem callable : spec.Valid :=
  spec.valid_of_total correct.2 fun e _ => total e

run_meta do
  for (outer, inner) in [(``correct, ``model_sound), (``model_sound, ``Checked.eval_simplify),
      (``Checked.eval_simplify, ``Checked.eval_simplify.judgment)] do
    let .thmInfo d ← Lean.getConstInfo outer | throwError "missing theorem {outer}"
    unless d.value.getUsedConstants.contains inner do throwError "{outer} bypasses {inner}"

run_meta do
  Svr.DependencyAudit.check [``correct]
    [``Smart.value_sum, ``Smart.Checked.value_sum.judgment, ``Laws.Runtime.Smart.drop_zero, ``Laws.Runtime.Smart.keep_add]
    [``Laws.Math.Expressions.evalSmartAdd]

run_meta Alaya.Language.audit [``Checked.eval_simplify.complete, ``Checked.eval_simplify.accounted,
  ``model_sound, ``correct, ``total, ``deterministic, ``callable]
#print axioms Transforms.Runtime.correct

end Transforms.Runtime
