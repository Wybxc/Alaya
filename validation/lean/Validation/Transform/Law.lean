import Validation.Math.Profile

/-! The execution contract uses one mathematical theorem. Its proof
may use only the constructor equations and structural rules below. -/
namespace Svr.Substitution
open Alaya.Proof Alaya.Language

def lawRules : List String := [
  "Expr.induction", "proof.cut", "Eq.trans",
  "Expr.subst_const", "Expr.subst_var", "Expr.subst_add", "Expr.subst_mul",
  "Expr.eval_const", "Expr.eval_var", "Expr.eval_add", "Expr.eval_mul"
]

def lawBasis : Basis := Validation.Math.profile.filterRules lawRules.contains

theorem law_rule (r : Rule) :
    r ∈ lawBasis.env.rules ↔ r ∈ Validation.Math.profile.env.rules ∧ r.id ∈ lawRules := by
  simp [lawBasis, Basis.filtered_rules]

theorem law_default (id : String) :
    id ∈ lawBasis.defaults ↔ id ∈ Validation.Math.profile.defaults ∧ id ∈ lawRules := by
  simp [lawBasis, Basis.filtered_defaults]

theorem no_shortcut (r : Rule) (h : r ∈ lawBasis.env.rules) :
    r.id ≠ "Expr.eval_subst" ∧ r.id ≠ "substitution::eval_subst" ∧
      r.id ≠ "substitution::eval_with" := by
  have mem := ((law_rule r).mp h).2
  simp only [lawRules, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

run_meta Alaya.Language.audit [``law_rule, ``law_default, ``no_shortcut]
#print axioms no_shortcut
end Svr.Substitution
