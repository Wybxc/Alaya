import Alaya.Proof.Judgment

/-!
A semantic model for an *optional* structured proof language.

This module is independent of the certificate checker. It models the logical
work a front end must justify. It does not assert that any parser or search
program implements these rules, or that an arbitrary Rust function is pure.
-/

namespace Alaya.Examples

/-- Each task has its own context. A refinement must supply a way to recover
the parent from *all* its children, even if a child has a fresh local variable. -/
inductive Plan {Task : Type} (valid : Task → Prop) : Task → Type 1 where
  | need (j : Task) : Plan valid j
  | refine {j : Task} {ι : Type} (sub : ι → Task)
      (rebuild : (∀ i, valid (sub i)) → valid j)
      (children : ∀ i, Plan valid (sub i)) : Plan valid j

namespace Plan

variable {Task : Type} {valid : Task → Prop} {j : Task}

/-- Every required leaf is discharged in its own local context. -/
def Covered : {j : Task} → Plan valid j → Prop
  | _, .need goal => valid goal
  | _, .refine _ _ children => ∀ i, Covered (children i)

theorem sound (p : Plan valid j) (h : Covered p) : valid j := by
  induction p with
  | need => exact h
  | refine _ rebuild _ ih => exact rebuild fun i => ih i (h i)

theorem sound_judgment {s : Signature} {n : Nat} {j : Proof.Judgment s n}
    (I : Interpretation s) (p : Plan (fun j : Proof.Judgment s n => j.holds I) j)
    (h : Covered p) : j.holds I :=
  sound p h

end Plan

/-- The proof author supplies symbolic propositions and mathematical values.
A split needs a covering principle. A call needs an actual implication.
A local witness is available only inside its continuation. -/
inductive Block (α : Type) : Type 1 where
  | skip
  | haveFact (p : Prop)
  | call (pre post : Prop) (lemmaProof : pre → post)
  | seq (first rest : Block α)
  | split (p : Prop) (cover : p ∨ ¬p) (yes no : Block α)
  | choose {β : Type} (p : β → Prop) (body : β → Block α)
  | ret (value : α)

namespace Block

variable {α : Type}

/-- K is the obligation on fallthrough. R is the postcondition on return.
See `ProofExecution` for a weakest-precondition theorem for this fragment. -/
def obligations : Block α → Prop → (α → Prop) → Prop
  | .skip, K, _ => K
  | .haveFact p, K, _ => p ∧ (p → K)
  | .call pre post _, K, _ => pre ∧ (post → K)
  | .seq a b, K, R => obligations a (obligations b K R) R
  | .split p _ a b, K, R => (p → obligations a K R) ∧ (¬p → obligations b K R)
  | .choose p body, K, R => (∃ y, p y) ∧ ∀ y, p y → obligations (body y) K R
  | .ret x, _, R => R x

/-- The external conclusion is fixed before the block is interpreted.
In particular, the result of existential elimination cannot mention y. -/
theorem reconstruct (s : Block α) {K G : Prop} {R : α → Prop}
    (checked : obligations s K R) (next : K → G) (done : ∀ x, R x → G) : G := by
  induction s generalizing K with
  | skip => exact next checked
  | haveFact _ => exact next (checked.2 checked.1)
  | call _ _ lemmaProof => exact next (checked.2 (lemmaProof checked.1))
  | seq _ _ left right =>
    exact left checked (fun h => right h next)
  | split _ cover _ _ yes no =>
    exact cover.elim (fun h => yes (checked.1 h) next) (fun h => no (checked.2 h) next)
  | choose _ _ ih =>
    obtain ⟨y, hy⟩ := checked.1
    exact ih y (checked.2 y hy) next
  | ret value => exact done value checked

/-- An explicit return is required on every reachable path. -/
theorem returns (s : Block α) {R : α → Prop} (h : obligations s False R) : ∃ x, R x :=
  reconstruct s h False.elim fun x hx => ⟨x, hx⟩

theorem establishes (s : Block Unit) {G : Prop} (h : obligations s G (fun _ => G)) : G :=
  reconstruct s h id fun _ => id

end Block
end Alaya.Examples
