import Svr.Proof.Sequence
import Svr.Proof.LogicalReturn

/-! Packaging a pure block at a declared continuation. The continuation may
only rely on the interface. All internal obligations remain mandatory. -/
namespace Svr.Script
open Alaya.Examples

variable {A B Γ : Type} {P : Prop} {Q : A → Prop} {K : B → Prop}

theorem asFact {b : Program Unit} (checked : wp b (fun _ => P)) : P := by
  obtain ⟨_,h⟩ := Block.returns _ checked
  exact h

theorem asExistential {b : Program A} (checked : wp b Q) : ∃ a, Q a :=
  Block.returns _ checked

theorem fact_equivalence (p : Prop) : (∃ b : Program Unit, wp b (fun _ => p)) ↔ p :=
  ⟨fun ⟨_,h⟩ => asFact h, fun h => ⟨ret (),h⟩⟩

theorem existential_equivalence (q : A → Prop) :
    (∃ b : Program A, wp b q) ↔ ∃ a, q a :=
  ⟨fun ⟨_,h⟩ => asExistential h, fun h => ⟨conclude q,(conclude_post q).mpr h⟩⟩

/-- Seal an implementation behind its postcondition before binding
its logical result. The inner proof is checked even for a constant k. -/
def bindAt (body : Program A) (post : A → Prop) (k : A → Program B) : Program B :=
  establish (wp body post) (.choose post k)

theorem wp_bindAt (b : Program A) (post : A → Prop) (k : A → Program B) :
    wp (bindAt b post k) K ↔ wp b post ∧ ∀ a, post a → wp (k a) K :=
  ⟨fun h => ⟨h.1,(h.2 h.1).2⟩,
    fun h => ⟨h.1,fun proof => ⟨asExistential proof,h.2⟩⟩⟩

theorem wp_cut (b : Program Unit) (k : Program B) :
    wp (bindAt b (fun _ => P) (fun _ => k)) K ↔ wp b (fun _ => P) ∧ (P → wp k K) := by
  rw [wp_bindAt]
  exact ⟨fun h => ⟨h.1,h.2 ()⟩,fun h => ⟨h.1,fun _ => h.2⟩⟩

theorem mandatory (b : Program A) (k : A → Program B) (h : wp (bindAt b Q k) K) :
    wp b Q := ((wp_bindAt ..).mp h).1

theorem replace (before after : Program A) (k : A → Program B)
    (new : wp after Q) (old : wp (bindAt before Q k) K) : wp (bindAt after Q k) K :=
  (wp_bindAt ..).mpr ⟨new,((wp_bindAt ..).mp old).2⟩

/-- Interpret Γ as the space of valuations of all visible binders.
Δ is the conjunction of hypotheses under that valuation. Universal
quantification prevents any local value from escaping its scope. -/
theorem replace_under (Δ : Γ → Prop) (post : Γ → A → Prop)
    (before after : Γ → Program A) (k : Γ → A → Program B) (goal : Γ → B → Prop)
    (new : ∀ ρ, Δ ρ → wp (after ρ) (post ρ))
    (old : ∀ ρ, Δ ρ → wp (bindAt (before ρ) (post ρ) (k ρ)) (goal ρ)) :
    ∀ ρ, Δ ρ → wp (bindAt (after ρ) (post ρ) (k ρ)) (goal ρ) :=
  fun ρ h => replace _ _ _ (new ρ h) (old ρ h)

theorem wp_mono (b : Program A) {p q : A → Prop} (h : wp b p)
    (stronger : ∀ a, p a → q a) : wp b q := by
  apply Block.obligations_of_safe
  intro o run
  have ho := Block.safe_of_obligations h o run
  cases o with
  | returned a => exact stronger a ho
  | next | failed => exact ho

theorem inline (b : Program A) (k : A → Program B)
    (h : wp (bindAt b Q k) K) : wp (bind b k) K :=
  let parts := (wp_bindAt ..).mp h
  (wp_bind ..).mpr (wp_mono b parts.1 parts.2)

theorem no_choice_leak :
    let k := fun a : Bool => ret a
    wp (bind (ret true) k) (· = true) ∧
    ¬ wp (bindAt (ret true) (fun _ => True) k) (· = true) := by
  intro k
  exact ⟨rfl, fun h => Bool.false_ne_true (((wp_bindAt ..).mp h).2 false trivial)⟩

run_meta Svr.audit [``asFact, ``asExistential, ``fact_equivalence, ``existential_equivalence,
  ``wp_bindAt, ``wp_cut, ``mandatory, ``replace, ``replace_under, ``wp_mono, ``inline, ``no_choice_leak]
#print axioms replace_under
#print axioms existential_equivalence

end Svr.Script
