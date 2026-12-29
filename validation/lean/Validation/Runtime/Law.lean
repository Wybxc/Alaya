import Validation.Math.Profile

/-! Independent policy for the universal statement shared by all four
runtime examples. Both proof styles get the very same ambient catalog. -/
namespace Svr.Owned
open Alaya.Proof Alaya.Language

def lawRules : List String := [
  "Expr.induction", "proof.cut", "Eq.trans",
  "Expr.simplify_const", "Expr.simplify_var", "Expr.simplify_add", "Expr.simplify_mul",
  "Expr.eval_const", "Expr.eval_var", "Expr.eval_add", "Expr.eval_mul", "Expr.eval_smartAdd"
]

def lawBasis : Basis := Validation.Math.profile.filterRules lawRules.contains

theorem law_rule (r : Rule) :
    r ∈ lawBasis.env.rules ↔ r ∈ Validation.Math.profile.env.rules ∧ r.id ∈ lawRules := by
  simp [lawBasis, Basis.filtered_rules]

theorem law_default (id : String) :
    id ∈ lawBasis.defaults ↔ id ∈ Validation.Math.profile.defaults ∧ id ∈ lawRules := by
  simp [lawBasis, Basis.filtered_defaults]

run_meta Alaya.Language.audit [``law_rule, ``law_default]
#print axioms law_rule

end Svr.Owned
