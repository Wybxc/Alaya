/-! Structural proof rules shared by mathematical libraries. -/
namespace Alaya.Logic

theorem cut (p q : Prop) (steps : p ∧ (p → q)) : q :=
  steps.2 steps.1

theorem any_witness (A : Type) (P : A → Prop) (q : Prop)
    (witness : ∃ x, P x) (next : ∀ x, P x → q) : q := Exists.elim witness next

theorem conditional (P G : Prop) (yes : P → G) (no : (P → False) → G) : G :=
  (Classical.em P).elim yes no

end Alaya.Logic
