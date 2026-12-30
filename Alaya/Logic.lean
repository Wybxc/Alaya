import Alaya.Calculus

/-! Structural proof rules shared by mathematical libraries. -/
namespace Alaya.Logic

theorem cut (p q : Prop) (steps : p ∧ (p → q)) : q :=
  Calculus.ordinary.bind (d := p ∧ (p → q)) (x := p) (y := p → q) (p := p) (q := q)
    (fun h => h) (fun h => h) (fun h => h.2 h.1) steps

theorem any_witness (A : Type) (P : A → Prop) (q : Prop)
    (witness : ∃ x, P x) (next : ∀ x, P x → q) : q := Exists.elim witness next

theorem conditional (P G : Prop) (yes : P → G) (no : (P → False) → G) : G :=
  (Classical.em P).elim yes no

end Alaya.Logic
