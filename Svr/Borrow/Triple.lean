import Svr.Borrow.Authority

/-! The boundary to pure proof programs. A triple accounts for the actual
outcome, owns the result state exactly once and also yields a pure fact.
A failed command has no triple, even when the pure postcondition is True. -/
namespace Svr.Borrow.Authority
open Noel
open scoped Noel.Logic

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
  obtain ⟨u, ok, same, _, r, _, update⟩ := adequate (h _ (inhabit s))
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

theorem step_triple {s t : State} {k : Region} {p : Pair} {i : Side} {γ : Name} {a : Action}
    (inv : Tracks k p i s) (ok : step s γ a = .ok t) :
    Triple s (step s γ a) (Tracks k p i) :=
  let after := inv.preserved ok
  Triple.intro ok (inv.identity.trans after.identity.symm) after

run_meta Alaya.Language.audit [``Triple.sound, ``Triple.frame, ``Triple.bind, ``Triple.no_failure, ``step_triple]

end Svr.Borrow.Authority
