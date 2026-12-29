import Alaya.Proof.Judgment

/-!
A semantic model for an *optional* structured proof language.

This module is independent of the certificate checker. It models the logical
work a front end must justify. It does not assert that any parser or search
program implements these rules.
-/

namespace Alaya.Proof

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

/-- The non-recursive use of a registered elimination principle needs a
rebuild proof. Branch scopes, including any IHs, live inside each task. -/
def refinePlan {D Task : Type} {valid : Task → Prop} {target : Task}
    (branches : D → Task) (recover : (∀ i, valid (branches i)) → valid target)
    (sub : ∀ i, Plan valid (branches i)) : Plan valid target :=
  .refine branches recover sub

end Alaya.Proof
