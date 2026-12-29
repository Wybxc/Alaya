import Svr.Logic.Symbolic.Interpretation
import Alaya.Language.Surface.ModuleClosed
import Svr.DependencyAudit
import Laws.Transform.Law
import Transforms.Substitution.Interface
import Transforms.Substitution.Refinement

/-! Link the separately checked higher-order Rust theorem to the source
semantics. No simplifier correctness theorem is needed for this part. -/
namespace Transforms.Substitution
open Laws.Transform Laws.Math.Expressions

set_option maxRecDepth 16384
set_option maxHeartbeats 18000000

run_meta do
  let result ← Alaya.Evidence.Surface.checkModule {basis := lawBasis}
    (include_str "program.json")
    (include_str "proof.rs")
    `Transforms.Substitution.Checked
  unless result.exports.map (·.1.id) == ["substitution::eval_subst"] do
    throwError "expected only the public substitution law"

/-- Fix the quantified statement independently of both input files. -/
theorem model_sound (e : Expr) (s : Nat → Expr) (ρ : Nat → Int) :
    (e.subst s).eval ρ = e.eval (fun i => (s i).eval ρ) :=
  Checked.eval_subst e s ρ

theorem correct : Implements source code spec := by
  refine ⟨⟨linked, Runtime.linked, Runtime.root_linked⟩, ?_⟩
  intro r out pre normal
  obtain rfl := (runs_iff _ _).mp normal
  refine ⟨valid_result r.slot pre.2.2 pre.1, ?_⟩
  intro ρ
  rw [model_sound]
  apply congrArg (Expr.eval r.input)
  funext i
  by_cases h : i = r.slot <;> simp [update, replace, h, Expr.eval]

def semantics : Svr.Logic.Semantics Request Expr :=
  .ofContract spec (Runs code) (fun x _ => total x) correct.2
    (fun _ _ _ => deterministic _)

theorem callable : spec.Valid := spec.valid_of_total correct.2 fun r _ => total r

run_meta do
  let .thmInfo t ← Lean.getConstInfo ``correct | throwError "missing theorem"
  for name in [``model_sound, ``runs_iff, ``linked] do
    unless t.value.getUsedConstants.contains name do throwError "missing dependency {name}"

run_meta do
  Svr.DependencyAudit.check [``correct]
    [``Checked.eval_subst, ``Checked.eval_subst.judgment,
     ``Checked.eval_with, ``Checked.eval_with.judgment,
     ``substConst, ``substVar, ``substAdd, ``substMul,
     ``evalConst, ``evalVar, ``evalAdd, ``evalMul] []

run_meta Alaya.Language.audit [``Checked.eval_with.complete, ``Checked.eval_with.accounted,
  ``Checked.eval_subst.complete, ``Checked.eval_subst.accounted, ``model_sound, ``correct, ``callable]
#print axioms model_sound
#print axioms correct

end Transforms.Substitution
