import Alaya.Program.Plan

/-! A context retains the original refinement, all siblings and each
intervening judgment. Only a subtree at the exact hole index can be
plugged into it. The task can carry a local context and permissions. -/
namespace Alaya.Program.Plan

inductive Context {Task : Type} (valid : Task → Prop) (hole : Task) : Task → Type 1 where
  | here : Context valid hole hole
  | under {j : Task} {ι : Type} (eq : DecidableEq ι) (sub : ι → Task)
      (rebuild : (∀ i, valid (sub i)) → valid j) (atChild : ι)
      (inner : Context valid hole (sub atChild))
      (siblings : ∀ i, i ≠ atChild → Plan valid (sub i)) :
      Context valid hole j

namespace Context
variable {Task : Type} {valid : Task → Prop} {hole root : Task}

def plug : {j : Task} → Context valid hole j → Plan valid hole → Plan valid j
  | _, .here, p => p
  | _, .under eq sub rebuild atChild inner siblings, p =>
    letI := eq
    .refine sub rebuild fun i =>
      if h : i = atChild then h.symm ▸ plug inner p else siblings i h

def Remaining : {j : Task} → Context valid hole j → Prop
  | _, .here => True
  | _, .under _ _ _ atChild inner siblings =>
    Remaining inner ∧ ∀ i (h : i ≠ atChild), (siblings i h).Covered

theorem coverage (c : Context valid hole root) (p : Plan valid hole) :
    (c.plug p).Covered ↔ p.Covered ∧ c.Remaining := by
  induction c with
  | here => exact ⟨fun h => ⟨h,trivial⟩, And.left⟩
  | under eq sub rebuild i inner siblings ih =>
    simp only [plug, Covered, Remaining]
    constructor
    · intro all
      have atHole := all i
      rw [dite_eq_left rfl] at atHole
      have parts := ih.mp atHole
      refine ⟨parts.1, parts.2, fun k h => ?_⟩
      have other := all k
      rw [dite_eq_right h] at other
      exact other
    · rintro ⟨hp, hi, hs⟩ k
      split
      · subst k
        exact ih.mpr ⟨hp, hi⟩
      · exact hs _ (by assumption)

/-- Substitution at any depth preserves all the other obligations.
No proof irrelevance of task data or equality of certificates is needed. -/
theorem replace (c : Context valid hole root) (old new : Plan valid hole)
    (was : (c.plug old).Covered) (now : new.Covered) :
    (c.plug new).Covered ∧ valid root := by
  have full := (c.coverage new).mpr ⟨now, ((c.coverage old).mp was).2⟩
  exact ⟨full, Plan.sound _ full⟩

end Context
end Alaya.Program.Plan
