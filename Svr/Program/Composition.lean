import Svr.Program.Sequence
import Svr.Program.LogicalReturn

/-! Packaging a pure block at a declared continuation. The continuation may
only rely on the interface. All internal obligations remain mandatory. -/
namespace Svr.Program
open Svr.Spec

variable {A B Γ : Type} {P : Prop} {Q : A → Prop} {K : B → Prop}

theorem asFact {b : Block Unit} (checked : wp b (fun _ => P)) : P := by
  obtain ⟨_,h⟩ := Block.returns _ checked
  exact h

theorem asExistential {b : Block A} (checked : wp b Q) : ∃ a, Q a :=
  Block.returns _ checked

theorem fact_equivalence (p : Prop) : (∃ b : Block Unit, wp b (fun _ => p)) ↔ p :=
  ⟨fun ⟨_,h⟩ => asFact h, fun h => ⟨ret (),h⟩⟩

theorem existential_equivalence (q : A → Prop) :
    (∃ b : Block A, wp b q) ↔ ∃ a, q a :=
  ⟨fun ⟨_,h⟩ => asExistential h, fun h => ⟨conclude q,(conclude_post q).mpr h⟩⟩

/-- Seal an implementation behind its postcondition before binding
its logical result. The inner proof is checked even for a constant k. -/
def bindAt (body : Block A) (post : A → Prop) (k : A → Block B) : Block B :=
  establish (wp body post) (.choose post k)

theorem wp_bindAt (b : Block A) (post : A → Prop) (k : A → Block B) :
    wp (bindAt b post k) K ↔ wp b post ∧ ∀ a, post a → wp (k a) K :=
  ⟨fun h => ⟨h.1,(h.2 h.1).2⟩,
    fun h => ⟨h.1,fun proof => ⟨asExistential proof,h.2⟩⟩⟩

theorem wp_cut (b : Block Unit) (k : Block B) :
    wp (bindAt b (fun _ => P) (fun _ => k)) K ↔ wp b (fun _ => P) ∧ (P → wp k K) := by
  rw [wp_bindAt]
  exact ⟨fun h => ⟨h.1,h.2 ()⟩,fun h => ⟨h.1,fun _ => h.2⟩⟩

theorem mandatory (b : Block A) (k : A → Block B) (h : wp (bindAt b Q k) K) :
    wp b Q := ((wp_bindAt ..).mp h).1

theorem replace (before after : Block A) (k : A → Block B)
    (new : wp after Q) (old : wp (bindAt before Q k) K) : wp (bindAt after Q k) K :=
  (wp_bindAt ..).mpr ⟨new,((wp_bindAt ..).mp old).2⟩

/-- Interpret Γ as the space of valuations of all visible binders.
Δ is the conjunction of hypotheses under that valuation. Universal
quantification prevents any local value from escaping its scope. -/
theorem replace_under (Δ : Γ → Prop) (post : Γ → A → Prop)
    (before after : Γ → Block A) (k : Γ → A → Block B) (goal : Γ → B → Prop)
    (new : ∀ ρ, Δ ρ → wp (after ρ) (post ρ))
    (old : ∀ ρ, Δ ρ → wp (bindAt (before ρ) (post ρ) (k ρ)) (goal ρ)) :
    ∀ ρ, Δ ρ → wp (bindAt (after ρ) (post ρ) (k ρ)) (goal ρ) :=
  fun ρ h => replace _ _ _ (new ρ h) (old ρ h)

/-- Calling an implementation through its declared postcondition and
calling the proved contract give exactly the same client obligation.
The implementation is checked at every legal argument. -/
theorem implementation {c : Contract Γ A} {body : Γ → Block A}
    (checked : Checks c body) (x : Γ) (k : A → Block B) :
    wp (establish (c.pre x) (bindAt (body x) (c.post x) k)) K ↔
      wp (invoke c (valid checked) x k) K :=
  (wp_establish ..).trans <| Iff.trans
    ⟨fun h => ⟨h.1, ((wp_bindAt ..).mp (h.2 h.1)).2⟩,
      fun h => ⟨h.1, fun pre => (wp_bindAt ..).mpr ⟨checked x pre, h.2⟩⟩⟩
    (wp_call ..).symm

/-- The same equivalence applies when the provider is an existential
derivation with no nameable witness. -/
theorem byExistence (c : Contract Γ A) (h : c.Valid) (x : Γ) (k : A → Block B) :
    wp (establish (c.pre x) (bindAt (conclude (c.post x)) (c.post x) k)) K ↔
      wp (invoke c h x k) K :=
  implementation ((checks_iff c).mpr h) x k

theorem wp_mono (b : Block A) {p q : A → Prop} (h : wp b p)
    (stronger : ∀ a, p a → q a) : wp b q := by
  apply Block.obligations_of_safe
  intro o run
  have ho := Block.safe_of_obligations h o run
  cases o with
  | returned a => exact stronger a ho
  | next | failed => exact ho

theorem inline (b : Block A) (k : A → Block B)
    (h : wp (bindAt b Q k) K) : wp (bind b k) K :=
  let parts := (wp_bindAt ..).mp h
  (wp_bind ..).mpr (wp_mono b parts.1 parts.2)

theorem no_choice_leak :
    let k := fun a : Bool => ret a
    wp (bind (ret true) k) (· = true) ∧
    ¬ wp (bindAt (ret true) (fun _ => True) k) (· = true) := by
  intro k
  exact ⟨rfl, fun h => Bool.false_ne_true (((wp_bindAt ..).mp h).2 false trivial)⟩

/-- Binding a logical package preserves its existential commitment and
requires a continuation for every admissible witness. -/
theorem unpack_wp {A B : Type} (p : A → Prop) (body : A → Svr.Program.Block B)
    (k : B → Prop) :
    Svr.Program.wp (Svr.Program.bindAt (Svr.Program.conclude p) p body) k ↔
    (∃ x, p x) ∧ ∀ x, p x → Svr.Program.wp (body x) k := by
  rw [Svr.Program.wp_bindAt, Svr.Program.conclude_post]

end Svr.Program
