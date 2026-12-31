import Svr.Logic.Program.Access
import Noel.Vault.Invariant

/-! Sharing a physical field between Noel threads. Only an atomic
instruction may open the invariant for a complete reduction. A client
retains the handle and must restore the protected assertion on every
possible result. -/
namespace Svr.Logic.Spatial
open Svr.Semantics.Boundary
open Svr.Semantics (Field)
open Svr.Rust (Rmw)
open Noel Ghost Jingle.Std Connectives MaskedUpdate
open scoped Noel.Logic

variable [m : Model] {E : CoPset} {N : Namespace}
  {e child : Expr} {P R : SpatialProp} {Q : Output → SpatialProp}

theorem withInvariant [atom : lang.Atomic e] (sub : nclose N ⊆ E)
    (body : P ∗ₙ R ⊢ₙ twp world (E \ nclose N) e (fun r => P ∗ₙ Q r)) :
    inv N P ∗ₙ R ⊢ₙ twp world E e Q := by
  let F := E \ nclose N
  let close := P -∗ₙ shift F E emp
  refine Complete.trans (BI.sep_mono_left (inv_open sub P)) ?_
  refine Complete.trans frame_right
    (Complete.trans (MaskedUpdate.mono ?_) (twp_atomic world atom))
  have exchange : ((P ∗ₙ close) ∗ₙ R) = ((P ∗ₙ R) ∗ₙ close) := by ac_rfl
  refine Complete.trans exchange.to_bi.mp ?_
  refine Complete.trans (BI.sep_mono_left body) (twp_post_frame world ?_)
  intro r
  have back : ((P ∗ₙ Q r) ∗ₙ close) = ((close ∗ₙ P) ∗ₙ Q r) := by ac_rfl
  refine Complete.trans back.to_bi.mp (Complete.trans (BI.sep_mono_left BI.wand_elim_left) ?_)
  exact Complete.trans frame_right (MaskedUpdate.mono BI.emp_sep.mp)

theorem sharedStep [lang.Atomic e] (sub : nclose N ⊆ E)
    (body : P ⊢ₙ twp world (E \ nclose N) e (fun r => P ∗ₙ Q r)) :
    inv N P ⊢ₙ twp world E e Q :=
  Complete.trans BI.sep_emp.mpr (withInvariant sub (Complete.trans BI.sep_emp.mp body))

/-- A child owns its proof at the full mask. In particular, partial
correctness imposes no obligation on the parent to wait for its exit. -/
theorem forkWP (child : Expr) :
    wp world ⊤ child world.forkPost ⊢ₙ wp world E (.fork child)
      (fun r => Connectives.pure (r = ⟨Svr.Semantics.ofFields [],none⟩)) :=
  wp_fork world (forkStep child)

theorem forkTWP (child : Expr) :
    twp world ⊤ child world.forkPost ⊢ₙ twp world E (.fork child)
      (fun r => Connectives.pure (r = ⟨Svr.Semantics.ofFields [],none⟩)) :=
  twp_fork world (forkStep child)

/-- Transfer one proof to the spawned thread. The continuation only
depends on the parent's part of the precondition. TWP needs both TWP
proofs because the scheduler may keep running the child. -/
theorem spawn {mode : Svr.Spec.Correctness}
    (first : P ⊢ₙ programWP mode ⊤ child world.forkPost)
    (parent : R ⊢ₙ programWP mode E e Q) :
    P ∗ₙ R ⊢ₙ programWP mode E (.seq (.fork child) (fun _ => e)) Q := by
  refine sequence (R := fun _ => R) ?_ (fun _ => parent)
  refine Complete.trans (BI.sep_mono_left first) ?_
  cases mode with
  | «partial» =>
    exact Complete.trans (BI.sep_mono_left (forkWP child))
      (wp_post_frame world fun _ => Jingle.BI.sep_elim_right)
  | total =>
    exact Complete.trans (BI.sep_mono_left (forkTWP child))
      (twp_post_frame world fun _ => Jingle.BI.sep_elim_right)

/-- The invariant may relate many logical states to the same word.
The additional assertion can own a resource that is never given to a
thread outside the atomic access. -/
structure CellProtocol [m : Model] where
  value : Nat → Int
  extra : Nat → SpatialProp := fun _ => emp

namespace CellProtocol
variable {x : Field} {n : Nat} {c : CellProtocol}

abbrev state (c : CellProtocol) (x : Field) (n : Nat) : SpatialProp :=
  someOf fun i => (space n ∗ₙ Memory.field resources x (c.value i)) ∗ₙ c.extra i

def shared (c : CellProtocol) (N : Namespace) (x : Field) (n : Nat) :=
  inv N (c.state x n)

theorem stateIntro (i : Nat) :
    (space n ∗ₙ Memory.field resources x (c.value i)) ∗ₙ c.extra i ⊢ₙ c.state x n :=
  BI.exists_intro (Ψ := fun j => (space n ∗ₙ Memory.field resources x (c.value j)) ∗ₙ c.extra j) i

theorem allocate [∀ i, Storable (c.extra i)] (i : Nat) :
    (space n ∗ₙ Memory.field resources x (c.value i)) ∗ₙ c.extra i ⊢ₙ
      shift E E (c.shared N x n) := by
  refine Complete.trans ?_ (inv_alloc E N (c.state x n))
  exact stateIntro i

theorem duplicate :
    c.shared N x n ⊢ₙ c.shared N x n ∗ₙ c.shared N x n :=
  BI.intuitionistically_sep_idem.mpr

/-- The index and old value are chosen on opening the invariant.
The client must give back the complete state at the new index. -/
theorem access [lang.Atomic e] (sub : nclose N ⊆ E)
    (next : Nat → Nat) (out : Nat → Int) {post : Int → SpatialProp}
    (op : ∀ i, space n ∗ₙ Memory.field resources x (c.value i) ⊢ₙ
      twp world (E \ nclose N) e (fun r =>
        Connectives.pure (r.observation 0 = out i) ∗ₙ
          space n ∗ₙ Memory.field resources x (c.value (next i))))
    (commit : ∀ i, c.extra i ∗ₙ R ⊢ₙ c.extra (next i) ∗ₙ post (out i)) :
    c.shared N x n ∗ₙ R ⊢ₙ twp world E e (fun r => post (r.observation 0)) := by
  refine withInvariant sub (Complete.trans BI.sep_exists_right.mp (BI.exists_elim fun i => ?_))
  refine Complete.trans BI.sep_assoc.mp ?_
  refine Complete.trans (BI.sep_mono (op i) (commit i)) (twp_post_frame world ?_)
  intro r
  refine BI.pure_elim (r.observation 0 = out i)
    (Complete.trans Jingle.BI.sep_elim_left Jingle.BI.sep_elim_left) fun ret => ?_
  rw [ret]
  refine Complete.trans (BI.sep_mono_left Jingle.BI.sep_elim_right) ?_
  exact Complete.trans BI.sep_assoc.mpr (BI.sep_mono_left (stateIntro (next i)))

theorem update (sub : nclose N ⊆ E) (op : Rmw) (arg : Int)
    (supported : Rmw.Supported x.type) (valid : x.type.lo ≤ arg ∧ arg ≤ x.type.hi)
    (next : Nat → Nat) {post : Int → SpatialProp}
    (step : ∀ i, c.value (next i) = op.next x.type (c.value i) arg)
    (commit : ∀ i, c.extra i ∗ₙ R ⊢ₙ c.extra (next i) ∗ₙ post (c.value i)) :
    c.shared N x n ∗ₙ R ⊢ₙ twp world E (.rmw op x arg) (fun r => post (r.observation 0)) := by
  refine access sub next c.value (post := post) (fun i => ?_) commit
  rw [step]
  exact rmw op arg supported valid

theorem store (sub : nclose N ⊆ E) (z : Int) (valid : x.type.lo ≤ z ∧ z ≤ x.type.hi)
    (next : Nat → Nat) {post : Int → SpatialProp}
    (step : ∀ i, c.value (next i) = z)
    (commit : ∀ i, c.extra i ∗ₙ R ⊢ₙ c.extra (next i) ∗ₙ post z) :
    c.shared N x n ∗ₙ R ⊢ₙ twp world E (.write x z) (fun r => post (r.observation 0)) := by
  refine access sub next (fun _ => z) (post := post) (fun i => ?_) commit
  rw [step]
  exact write z valid

theorem load (sub : nclose N ⊆ E) {post : Int → SpatialProp}
    (commit : ∀ i, c.extra i ∗ₙ R ⊢ₙ c.extra i ∗ₙ post (c.value i)) :
    c.shared N x n ∗ₙ R ⊢ₙ twp world E (.read x) (fun r => post (r.observation 0)) := by
  refine access sub id c.value (post := post) (fun i => ?_) commit
  refine Complete.trans BI.sep_symm
    (Complete.trans (BI.sep_mono_left (read x (c.value i))) (twp_post_frame world ?_))
  intro r
  exact Complete.trans BI.sep_assoc.mp (BI.sep_mono_right BI.sep_symm)

/-- A persistent handle may be supplied to both branches. The invariant's
linear contents are transferred to the store only once. -/
theorem parallel {mode : Svr.Spec.Correctness}
    (forked : c.shared N x n ⊢ₙ programWP mode ⊤ child world.forkPost)
    (parent : c.shared N x n ⊢ₙ programWP mode E e Q) :
    c.shared N x n ⊢ₙ programWP mode E (.seq (.fork child) (fun _ => e)) Q :=
  Complete.trans duplicate (spawn forked parent)

theorem start [∀ i, Storable (c.extra i)] (i : Nat) {mode : Svr.Spec.Correctness}
    (body : c.shared N x n ⊢ₙ programWP mode E e Q) :
    (space n ∗ₙ Memory.field resources x (c.value i)) ∗ₙ c.extra i ⊢ₙ
      programWP mode E e Q := by
  refine Complete.trans (allocate (E := E) (N := N) (c := c) (x := x) (n := n) i) (Complete.trans (MaskedUpdate.mono body) ?_)
  cases mode with
  | «partial» => exact fupd_wp world
  | total => exact fupd_twp world

end CellProtocol

end Svr.Logic.Spatial
