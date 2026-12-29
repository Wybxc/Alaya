import LifetimeLogic.Loan
import Noel.Core.BI
import Noel.Core.Frame

/-! One exclusive current state per allocation. Other allocations can
be framed. A ghost update alone never authorizes a machine step. -/
namespace LifetimeLogic.Authority
open Noel
open scoped Noel.Logic

class Located (S : Type) where
  region : S → Region
  Failure : Type

open Located

inductive Piece (S : Type) where
  | free
  | owns (state : S)
  | conflict

variable {S : Type}

def combine : Piece S → Piece S → Piece S
  | .free, a | a, .free => a
  | _, _ => .conflict

def Resource (S : Type) := Nat → Piece S

instance algebra : RA (Resource S) where
  unit := fun _ => .free
  op a b := fun k => combine (a k) (b k)
  valid a := ∀ k, a k ≠ .conflict
  core _ := fun _ => .free
  assoc a b c := by
    funext k
    change combine (combine (a k) (b k)) (c k) = combine (a k) (combine (b k) (c k))
    cases a k <;> cases b k <;> cases c k <;> rfl
  comm a b := by
    funext k
    cases a k <;> cases b k <;> rfl
  unit_r a := by funext k; cases a k <;> rfl
  unit_ok := fun _ h => nomatch h
  valid_left := by
    intro a b h k eq
    apply h k
    change combine (a k) (b k) = .conflict
    rw [eq]
    cases b k <;> rfl
  core_left a := by funext k; cases a k <;> rfl
  core_idem _ := rfl
  core_mono _ _ := ⟨fun _ => .free, rfl⟩

abbrev Spatial (S : Type) := Assertion (Resource S)

variable [Located S]

def one (s : S) : Resource S :=
  fun k => if k = (region s).allocation then .owns s else .free

def own (s : S) : Spatial S := Assertion.own (one s)

theorem one_valid (s : S) : RA.valid (one s) := by
  intro k
  simp [one]; split <;> simp

theorem inhabit (s : S) : (own s).holds ⟨one s, one_valid s⟩ := extends_refl _

private theorem disjoint {s : S} {f : Resource S}
    (h : RA.valid (RA.op (one s) f)) : f (region s).allocation = .free := by
  specialize h (region s).allocation
  change combine (one s _) (f _) ≠ .conflict at h
  simp only [one, ↓reduceIte] at h
  cases e : f (region s).allocation <;> simp [e, combine] at h ⊢

theorem exclusive {s t : S} (eq : (region s).allocation = (region t).allocation)
    (r : Good (Resource S)) : ¬ (own s ∗ₙ own t).holds r := by
  rintro ⟨a, b, ⟨frame, combined⟩, ⟨x, hx⟩, ⟨y, hy⟩⟩
  have va := a.property
  have vb := b.property
  have valid : RA.valid (RA.op a.val b.val) :=
    RA.valid_left (b := frame) (combined.symm ▸ r.property)
  rw [← hx] at va valid
  rw [← hy] at vb valid
  have u := disjoint va
  have v := disjoint vb
  apply valid (region s).allocation
  change combine (combine (one s _) (x _)) (combine (one t _) (y _)) = .conflict
  rw [← eq] at v
  simp [one, u, v, ← eq, combine]

private theorem preserve {s t : S} (eq : (region s) = (region t))
    {f : Resource S} (v : RA.valid (RA.op (one s) f)) : RA.valid (RA.op (one t) f) := by
  intro k
  change combine (one t k) (f k) ≠ .conflict
  by_cases key : k = (region s).allocation
  · simp [one, ← eq, key, disjoint v, combine]
  · specialize v k
    change combine (one s k) (f k) ≠ .conflict at v
    simpa [one, ← eq, key] using v

private theorem replace {s t : S} (eq : (region s) = (region t)) :
    own s ⊢ₙ BasicUpdate.upd (own t) := by
  intro r h
  exact ⟨⟨one s, one_valid s⟩, h, fun _ v =>
    ⟨⟨one t, one_valid t⟩, preserve eq v, inhabit t⟩⟩

/-- A successful primitive transfers ownership to its continuation, via
a separating implication. A failed or region-changing primitive has false WP. -/
def wp (s : S) (result : Except (Failure S) S) : Frame.Transformer S (Spatial S) :=
  fun K =>
    match result with
    | .error _ => Noel.Connectives.pure False
    | .ok t =>
      if (region s) = (region t) then own s ∗ₙ (own t -∗ₙ K t) else Noel.Connectives.pure False

theorem wp_ok {s t : S} (eq : (region s) = (region t)) (K : S → Spatial S)
    (next : own t ⊢ₙ K t) : own s ⊢ₙ wp s (.ok t) K := by
  simp only [wp, ite_eq_left eq]
  exact Complete.trans BI.sep_emp.mpr
    (BI.sep_mono_right (BI.wand_intro (Complete.trans BI.emp_sep.mp next)))

omit [Located S] in
private theorem wand_frame (P Q R : Spatial S) :
    (P -∗ₙ Q) ∗ₙ R ⊢ₙ P -∗ₙ (Q ∗ₙ R) := by
  apply BI.wand_intro
  rw [BI.sep_assoc.to_eq, (BI.sep_comm (P := R)).to_eq, ← BI.sep_assoc.to_eq]
  exact BI.sep_mono_left BI.wand_elim_left

theorem strong (s : S) (out : Except (Failure S) S) : Frame.Strong (wp s out) := by
  intro K R
  cases out with
  | error => exact fun _ ⟨_, _, _, h, _⟩ => False.elim h
  | ok t =>
    by_cases eq : (region s) = (region t)
    · simp only [wp, ite_eq_left eq, Frame.add]
      exact Complete.trans BI.sep_assoc_l (BI.sep_mono_right (wand_frame _ _ _))
    · simp only [wp, ite_eq_right eq]
      exact fun _ ⟨_, _, _, h, _⟩ => False.elim h

theorem adequate {s : S} {out : Except (Failure S) S} {K : S → Spatial S}
    {r : Good (Resource S)} (h : (wp s out K).holds r) :
    ∃ t, out = .ok t ∧ (region s) = (region t) ∧ (own s).holds r ∧
      (BasicUpdate.upd (K t)).holds r := by
  cases out with
  | error => exact False.elim h
  | ok t =>
    simp only [wp] at h
    split at h
    · rename_i eq
      refine ⟨t, rfl, eq, ?_, ?_⟩
      · obtain ⟨a,b,e,p,_⟩ := h
        exact (own s).grow (extends_trans ⟨b.val, rfl⟩ e) p
      · exact (Complete.trans (BI.sep_mono_left (replace eq))
          (Complete.trans BasicUpdate.frame_right (BasicUpdate.mono BI.wand_elim_right))) r h
    · exact False.elim h

def post (Q : S → Prop) (s : S) : Spatial S :=
  own s ∧ₙ Noel.Connectives.pure (Q s)

def Triple (s : S) (out : Except (Failure S) S) (Q : S → Prop) : Prop :=
  own s ⊢ₙ wp s out (post Q)

namespace Triple
variable {s t : S} {out : Except (Failure S) S} {Q R : S → Prop}

theorem intro (ok : out = .ok t) (same : (region s) = (region t)) (q : Q t) :
    Triple s out Q := by
  subst out
  exact wp_ok same _ (BI.and_intro Complete.refl (BI.pure_intro q))

theorem sound (h : Triple s out Q) : ∃ u, out = .ok u ∧ (region s) = (region u) ∧ Q u := by
  obtain ⟨u, ok, same, _, r, _, update⟩ := adequate (h _ (inhabit s))
  obtain ⟨_, _, _, fact⟩ := update RA.unit (by rw [RA.unit_r]; exact r.property)
  exact ⟨u, ok, same, fact⟩

theorem frame (h : Triple s out Q) (F : Spatial S) :
    own s ∗ₙ F ⊢ₙ wp s out (fun u => post Q u ∗ₙ F) :=
  Complete.trans (BI.sep_mono_left h) (strong s out _ F)

theorem mono (h : Triple s out Q) (next : ∀ u, Q u → R u) : Triple s out R := by
  obtain ⟨u, ok, eq, q⟩ := h.sound
  exact intro ok eq (next _ q)

/-- Run the continuation with the transferred state. No saved permission
for the old state is included in the continuation's footprint. -/
theorem bind (h : Triple s out Q) (next : S → Except (Failure S) S)
    (k : ∀ u, Q u → Triple u (next u) R) : Triple s (out >>= next) R := by
  obtain ⟨u, ok, eq, q⟩ := h.sound
  obtain ⟨v, ok', eq', r⟩ := (k u q).sound
  subst out
  exact intro ok' (eq.trans eq') r

theorem no_failure (fault : (Failure S)) : ¬ Triple s (.error fault) Q := by
  intro h
  obtain ⟨_, bad, _⟩ := h.sound
  contradiction

end Triple

end LifetimeLogic.Authority
