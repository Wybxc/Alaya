import ProofBook
import Svr.Transform.Interface
import Svr.Transform.Refinement

/-! Link the separately checked higher-order Rust theorem to the source
semantics. No simplifier correctness theorem is needed for this part. -/
namespace Svr.Substitution
open Alaya.Examples.Expressions

theorem correct : Implements source code spec := by
  refine ⟨⟨linked, Owned.linked, Owned.root_linked⟩, ?_⟩
  intro r out pre normal
  obtain rfl := (runs_iff _ _).mp normal
  refine ⟨valid_result r.slot pre.2.2 pre.1, ?_⟩
  intro ρ
  rw [ProofBook.eval_subst]
  apply congrArg (Expr.eval r.input)
  funext i
  by_cases h : i = r.slot <;> simp [update, replace, h, Expr.eval]

theorem callable : spec.Valid := spec.valid_of_total correct.2 fun r _ => total r

run_meta do
  let .thmInfo t ← Lean.getConstInfo ``correct | throwError "missing theorem"
  for name in [``ProofBook.eval_subst, ``runs_iff, ``linked] do
    unless t.value.getUsedConstants.contains name do throwError "missing dependency {name}"

run_meta Svr.audit [``correct, ``callable]
#print axioms correct

end Svr.Substitution
