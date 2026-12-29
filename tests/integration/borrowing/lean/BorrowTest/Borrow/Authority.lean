import BorrowTest.Borrow.Observation
import LifetimeLogic.Noel
import Noel.Core.Frame

/-! Test a state-passing client of the lifetime authority. The local
machine uses Except to report failures and has one heap cell per pair. -/
namespace BorrowTest.Borrow.Authority
open Noel
open scoped Noel.Logic

private abbrev signature := LifetimeLogic.Authority.single State
abbrev Resource := Vault.Res signature.User (Vault.Formula signature)
abbrev Spatial := iProp signature
abbrev own (s : State) : Spatial := LifetimeLogic.Authority.own s.region s

theorem inhabit (s : State) : ∃ r, (own s).holds r :=
  LifetimeLogic.Authority.inhabit s.region s

theorem exclusive {s t : State} (eq : s.region.allocation = t.region.allocation)
    (r : Good Resource) : ¬ (own s ∗ₙ own t).holds r :=
  LifetimeLogic.Authority.exclusive (σ := signature) eq s t r

private theorem replace {s t : State} (eq : s.region = t.region) :
    own s ⊢ₙ BasicUpdate.upd (own t) := by
  unfold own
  rw [eq]
  exact LifetimeLogic.Authority.update _ _ _

/-- A successful primitive transfers ownership to its continuation, via
a separating implication. A failed or region-changing primitive has false WP. -/
def wp (s : State) (result : Except Fault State) : Frame.Transformer State Spatial :=
  fun K =>
    match result with
    | .error _ => Noel.Connectives.pure False
    | .ok t =>
      if s.region = t.region then own s ∗ₙ (own t -∗ₙ K t) else Noel.Connectives.pure False

theorem wp_ok {s t : State} (eq : s.region = t.region) (K : State → Spatial)
    (next : own t ⊢ₙ K t) : own s ⊢ₙ wp s (.ok t) K := by
  simp only [wp, ite_eq_left eq]
  exact Complete.trans BI.sep_emp.mpr
    (BI.sep_mono_right (BI.wand_intro (Complete.trans BI.emp_sep.mp next)))

private theorem wand_frame (P Q R : Spatial) :
    (P -∗ₙ Q) ∗ₙ R ⊢ₙ P -∗ₙ (Q ∗ₙ R) := by
  apply BI.wand_intro
  rw [BI.sep_assoc.to_eq, (BI.sep_comm (P := R)).to_eq, ← BI.sep_assoc.to_eq]
  exact BI.sep_mono_left BI.wand_elim_left

theorem strong (s : State) (out : Except Fault State) : Frame.Strong (wp s out) := by
  intro K R
  cases out with
  | error => exact fun _ ⟨_, _, _, h, _⟩ => False.elim h
  | ok t =>
    by_cases eq : s.region = t.region
    · simp only [wp, ite_eq_left eq, Frame.add]
      exact Complete.trans BI.sep_assoc_l (BI.sep_mono_right (wand_frame _ _ _))
    · simp only [wp, ite_eq_right eq]
      exact fun _ ⟨_, _, _, h, _⟩ => False.elim h

theorem adequate {s : State} {out : Except Fault State} {K : State → Spatial}
    {r : Good Resource} (h : (wp s out K).holds r) :
    ∃ t, out = .ok t ∧ s.region = t.region ∧ (own s).holds r ∧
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

def post (Q : State → Prop) (s : State) : Spatial :=
  own s ∧ₙ Noel.Connectives.pure (Q s)

def Triple (s : State) (out : Except Fault State) (Q : State → Prop) : Prop :=
  own s ⊢ₙ wp s out (post Q)

namespace Triple
variable {s t : State} {out : Except Fault State} {Q R : State → Prop}

theorem intro (ok : out = .ok t) (same : s.region = t.region) (q : Q t) :
    Triple s out Q := by
  subst out
  exact wp_ok same _ (BI.and_intro Complete.refl (BI.pure_intro q))

theorem sound (h : Triple s out Q) : ∃ u, out = .ok u ∧ s.region = u.region ∧ Q u := by
  obtain ⟨initial, valid⟩ := inhabit s
  obtain ⟨u, ok, same, _, r, _, update⟩ := adequate (h initial valid)
  obtain ⟨_, _, _, fact⟩ := update RA.unit (by rw [RA.unit_r]; exact r.property)
  exact ⟨u, ok, same, fact⟩

theorem frame (h : Triple s out Q) (F : Spatial) :
    own s ∗ₙ F ⊢ₙ wp s out (fun u => post Q u ∗ₙ F) :=
  Complete.trans (BI.sep_mono_left h) (strong s out _ F)

theorem mono (h : Triple s out Q) (next : ∀ u, Q u → R u) : Triple s out R := by
  obtain ⟨u, ok, eq, q⟩ := h.sound
  exact intro ok eq (next _ q)

/-- Run the continuation with the transferred state. No saved permission
for the old state is included in the continuation's footprint. -/
theorem bind (h : Triple s out Q) (next : State → Except Fault State)
    (k : ∀ u, Q u → Triple u (next u) R) : Triple s (out >>= next) R := by
  obtain ⟨u, ok, eq, q⟩ := h.sound
  obtain ⟨v, ok', eq', r⟩ := (k u q).sound
  subst out
  exact intro ok' (eq.trans eq') r

theorem no_failure (fault : Fault) : ¬ Triple s (.error fault) Q := by
  intro h
  obtain ⟨_, bad, _⟩ := h.sound
  contradiction

end Triple

run_meta Alaya.Language.audit [``exclusive, ``inhabit, ``strong, ``adequate]

end BorrowTest.Borrow.Authority
