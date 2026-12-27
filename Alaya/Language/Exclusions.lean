import Alaya.Language.Basis

/-! Verifier-selected exclusions are applied to the whole file before
decoding any program or answer. They only reduce an existing profile. -/
namespace Alaya.Language
open Alaya.Proof

def Basis.excluding (b : Basis) (ids : List String) : Basis :=
  b.filterRules (fun id => !ids.contains id)

theorem Basis.excluding_rules (b : Basis) (ids : List String) (r : Rule) :
    r ∈ (b.excluding ids).env.rules ↔ r ∈ b.env.rules ∧ r.id ∉ ids := by
  simp [excluding, filtered_rules]

theorem Basis.excluding_defaults (b : Basis) (ids : List String) (id : String) :
    id ∈ (b.excluding ids).defaults ↔ id ∈ b.defaults ∧ id ∉ ids := by
  simp [excluding, filtered_defaults]

theorem Basis.excluding_one (b : Basis) (id : String) :
    b.excluding [id] = b.without id := by
  unfold excluding without
  apply congrArg b.filterRules
  funext x
  exact Bool.eq_iff_iff.mpr (by simp)

theorem Basis.excluding_none (b : Basis) : b.excluding [] = b := by
  have keep {α : Type} (xs : List α) : xs.filter (fun _ => true) = xs :=
    List.filter_eq_self.mpr (by simp)
  simp [excluding, filterRules, keep]

run_meta Alaya.Language.audit [``Basis.excluding_rules, ``Basis.excluding_defaults, ``Basis.excluding_one,
  ``Basis.excluding_none]
#print axioms Basis.excluding_rules
end Alaya.Language
