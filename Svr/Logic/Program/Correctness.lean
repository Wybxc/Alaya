import Svr.Spec.Correctness
import Svr.Logic.Program.World

/-! Both correctness modes use Noel's own fixed points. An open instruction
can use a loop hypothesis only under a real `stepWP`. We check this locally
using well-founded trees of unfoldings. Branches may have arbitrary small
index types. This matters for updates with existential witnesses, where
finite approximations alone would need a continuity assumption.

At the public boundary `Stage.close` recovers the greatest fixed point by
coinduction. Trees are proof indices only. They never bound Rust execution,
occur in program state, or constrain a caller's ghost signature. -/
namespace Svr.Logic.Spatial
open Svr.Semantics.Boundary Svr.Spec
open Noel Jingle.Std Connectives MaskedUpdate
open scoped Noel.Logic

variable [m : Model]

def programWP (mode : Correctness) (E : CoPset) (e : Expr) (Q : Output → SpatialProp) :
    SpatialProp :=
  match mode with
  | .partial => wp world E e Q
  | .total => twp world E e Q

theorem programWP.weaken {p r : Correctness} (h : p.covers r)
    (E : CoPset) (e : Expr) (Q : Output → SpatialProp) :
    programWP p E e Q ⊢ₙ programWP r E e Q := by
  cases p <;> cases r <;> first
    | exact Complete.refl
    | exact twp_implies_wp world _ _ _
    | simp [Correctness.covers] at h

inductive Depth : Type 1 where
  | node {ι : Type} (child : ι → Depth)

namespace Depth

def approx : Depth → Family lang SpatialProp
  | .node child => stepWP world fun q => all fun j => approx (child j) q

theorem contract (d : Depth) : FP.Below (stepWP world (approx d)) (approx d) := by
  induction d with
  | node f ih =>
    rw [approx]
    apply step_mono
    intro q
    refine BI.forall_intro fun j => Complete.trans (step_mono world ?_ q) (ih j q)
    exact fun _ => BI.forall_elim j

theorem project {ι : Type} (f : ι → Depth) (j : ι) :
    FP.Below (approx (.node f)) (approx (f j)) := by
  rw [approx]
  intro q
  exact Complete.trans (step_mono world (fun _ => BI.forall_elim j) q) (contract (f j) q)

theorem of_wp (d : Depth) : FP.Below (FP.greatest (stepWP world)) (approx d) := by
  induction d with
  | node f ih =>
    rw [approx]
    intro q
    refine Complete.trans (FP.unroll (step_mono world) q) (step_mono world ?_ q)
    exact fun q => BI.forall_intro fun j => ih j q

/-- The range of all approximants is small even though the type of
trees is large. A single node can therefore range over representatives
of every distinct approximant in the chosen model. -/
theorem close {P : SpatialProp} (q : Query lang SpatialProp)
    (h : ∀ d, P ⊢ₙ approx d q) : P ⊢ₙ FP.greatest (stepWP world) q := by
  let Index := { X : Family lang SpatialProp // ∃ d, approx d = X }
  let rep : Index → Depth := fun x => Classical.choose x.property
  let X : Family lang SpatialProp := fun q => all fun j => approx (rep j) q
  have pref : FP.Below X (stepWP world X) := by
    intro t
    let d := Depth.node rep
    let i : Index := ⟨approx d, d, rfl⟩
    have eq : approx (rep i) = approx d := Classical.choose_spec i.property
    have pick : X t ⊢ₙ approx (rep i) t := BI.forall_elim i
    rw [eq] at pick
    exact pick
  exact Complete.trans (BI.forall_intro fun j => h (rep j)) (FP.coinduct pref q)

end Depth

inductive Stage where
  | total
  | observe (depth : Depth)

namespace Stage

def check (stage : Stage) (E : CoPset) (e : Expr) (Q : Output → SpatialProp) : SpatialProp :=
  match stage with
  | .total => twp world E e Q
  | .observe d => d.approx ⟨E,e,Q⟩

inductive Earlier : Stage → Stage → Prop where
  | total : Earlier .total .total
  | child {ι : Type} (f : ι → Depth) (j : ι) :
      Earlier (.observe (f j)) (.observe (.node f))

variable {a b : Stage} {E : CoPset} {e : Expr} {Q : Output → SpatialProp}

def residual : Stage → Family lang SpatialProp
  | .total => FP.least (stepWP world)
  | .observe (.node f) => fun q => all fun j => (f j).approx q

theorem roll : stepWP world a.residual ⟨E,e,Q⟩ ⊢ₙ a.check E e Q := by
  cases a with
  | total => exact (twp_unfold world E e Q).mpr
  | observe d => cases d; exact Complete.refl

theorem advance {P : SpatialProp} (h : ∀ t, Earlier t a → P ⊢ₙ check t E e Q) :
    P ⊢ₙ a.residual ⟨E,e,Q⟩ := by
  cases a with
  | total => exact h _ .total
  | observe d =>
    cases d with
    | node f => exact BI.forall_intro fun j => h _ (.child f j)

theorem down (h : Earlier a b) : b.check E e Q ⊢ₙ a.check E e Q := by
  cases h with
  | total => exact Complete.refl
  | child f j => exact Depth.project f j ⟨E,e,Q⟩

theorem absorb : shift E E (a.check E e Q) ⊢ₙ a.check E e Q := by
  cases a with
  | total => exact fupd_twp world
  | observe d =>
    cases d with
    | node f => exact absorb_stepWP world (fun q => all fun j => (f j).approx q) ⟨E,e,Q⟩

end Stage

end Svr.Logic.Spatial
