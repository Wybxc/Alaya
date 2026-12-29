import LifetimeLogic.Realization
import Noel.Ghost.Heap
import Noel.Vault.Invariant

/-! The lifetime protocol owns one named Noel cell per allocation.
The name survives address reuse. The generation is part of the contents.
A ghost update carries no authority to take a machine step. -/
namespace LifetimeLogic.Authority
open Noel Ghost Connectives
open scoped Noel.Logic

inductive Role (S : Type)
abbrev Resource (S : Type) := Heap.Resource Unit (Nat × S)
abbrev single (S : Type) := Signature.bank (Role S) (Resource S)

variable {S : Type} {σ : Signature} [InG σ (Role S) (Resource S)]

private def name (S : Type) (k : Region) : Ghost.Name (Role S) := ⟨k.allocation⟩

private def cell (k : Region) (s : S) : Heap.Map Unit (Nat × S) :=
  Heap.Map.empty.set () (some (k.generation, s))

/-- The full share and the authority are kept together. Distinct
allocations can be framed independently in the same ghost signature. -/
abbrev own (k : Region) (s : S) : iProp σ :=
  Heap.interp (name S k) (cell k s) ∗ₙ Heap.pointsTo (name S k) () 1 (k.generation, s)

theorem inhabit (k : Region) (s : S) : ∃ r, (own (σ := σ) k s).holds r := by
  let h := cell k s
  let full := RA.op (Heap.authority h) (Heap.fragment () 1 (k.generation,s))
  have valid := (component_valid (s := σ) (name S k) full).mpr
    (Heap.full_valid (by simp [h, cell]))
  refine ⟨⟨_, Vault.start_valid valid⟩, ?_⟩
  have split : Vault.userOwn (s := σ) (component (name S k) full) ⊢ₙ own k s := by
    unfold own Heap.interp Heap.pointsTo
    rw [own_op, own_plain]
  exact Complete.trans (BI.sep_mono BIAffine.drop split) BI.emp_sep.mp
    _ (Vault.start_pool (Vault.denote (s := σ)) valid)

/-- Each activation can start with a fresh ghost identity. The allocation
number comes from Noel and does not have to be supplied by the program. -/
theorem fresh (s : S) :
    (emp : iProp σ) ⊢ₙ BasicUpdate.upd (someOf fun k : Region => own k s) := by
  let h := cell ⟨0,0⟩ s
  let full := RA.op (Heap.authority h) (Heap.fragment () 1 (0,s))
  have valid : RA.valid full := Heap.full_valid (by simp [h, cell])
  refine Complete.trans (own_alloc σ (Role S) full valid) (BasicUpdate.mono ?_)
  apply BI.exists_elim
  intro γ
  refine BI.exists_intro_trans ⟨γ.index,0⟩ ?_
  unfold own Heap.interp Heap.pointsTo
  rw [own_op]
  exact Complete.refl

theorem exclusive {k l : Region} (same : k.allocation = l.allocation) (s t : S) :
    own (σ := σ) k s ∗ₙ own l t ⊢ₙ Connectives.pure False := by
  have eq : name S l = name S k := congrArg Ghost.Name.mk same.symm
  unfold own
  rw [eq]
  refine Complete.trans (BI.sep_mono (Complete.trans (BI.sep_mono_left BIAffine.drop) BI.emp_sep.mp)
    (Complete.trans (BI.sep_mono_left BIAffine.drop) BI.emp_sep.mp)) ?_
  exact Complete.trans (Heap.distinct _ _ _ _ _) (BI.pure_mono fun ne => ne rfl)

/-- This rule changes the ghost contents at a fixed allocation and
generation. The protocol evidence for each change is supplied separately. -/
theorem update (k : Region) (s t : S) :
    own (σ := σ) k s ⊢ₙ BasicUpdate.upd (own k t) := by
  have get : (cell k s).lookup () = some (k.generation,s) := by simp [cell]
  simpa only [own, cell, Heap.Map.set_set] using
    Heap.store (s := σ) (name S k) get (k.generation,t)

section Protocol
variable [InG σ (Role Permissions) (Resource Permissions)]

/-- The lifetime proof is required at every transition, including for an
activation or a release that leaves the physical bytes unchanged. -/
theorem transition {ps qs : Permissions} {op : Operation}
    (legal : Legal ps op qs) (k : Region) :
    own (σ := σ) k ps ⊢ₙ BasicUpdate.upd (own k qs) := by
  cases legal with
  | access => exact BasicUpdate.intro
  | borrow | activate | recover | move | release => exact update k _ _

theorem advance {ps qs : Permissions} {ops : List Operation} (trace : Trace ps ops qs) (k : Region) :
    own (σ := σ) k ps ⊢ₙ BasicUpdate.upd (own k qs) := by
  induction trace with
  | nil => exact BasicUpdate.intro
  | cons legal _ ih =>
    exact Complete.trans (transition legal k)
      (Complete.trans (BasicUpdate.mono ih) BasicUpdate.trans)

/-- Replay updates the permission graph and delivers the final values
observed at releases. The caller keeps an arbitrary disjoint frame. -/
theorem replay_frame {ps qs : Permissions} {ops : List Operation} {V : Type}
    (verified : replay ps ops = .ok qs) (k : Region) (store : Nat → V) (F : iProp σ) :
    own k ps ∗ₙ F ⊢ₙ BasicUpdate.upd
      ((own k qs ∧ₙ Connectives.pure (∃ finals, Observed k store ps ops qs finals)) ∗ₙ F) := by
  have trace := replay_sound verified
  have observed := trace.observe k store
  refine Complete.trans (BI.sep_mono_left (advance trace k)) ?_
  exact Complete.trans BasicUpdate.frame_right
    (BasicUpdate.mono (BI.sep_mono_left (BI.and_intro Complete.refl (BI.pure_intro observed))))

end Protocol
end LifetimeLogic.Authority
