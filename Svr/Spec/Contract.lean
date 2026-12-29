/-! A relation may have many witnesses. Runtime realizations are judged on
all normal returns. A logical call additionally needs a witness commitment. -/
namespace Svr.Spec

structure Contract (α β : Type) where
  pre : α → Prop
  post : α → β → Prop

namespace Contract
variable {α β : Type} (c : Contract α β)

def Valid : Prop := ∀ a, c.pre a → ∃ b, c.post a b

def Refines (run : α → β → Prop) : Prop :=
  ∀ a b, c.pre a → run a b → c.post a b

theorem valid_of_total {run : α → β → Prop} (h : c.Refines run)
    (total : ∀ a, c.pre a → ∃ b, run a b) : c.Valid := by
  intro a ha
  obtain ⟨b, hb⟩ := total a ha
  exact ⟨b, h a b ha hb⟩

/-- Logical clients must handle every result allowed by the interface. -/
def call (a : α) (K : β → Prop) : Prop :=
  c.pre a ∧ ∀ b, c.post a b → K b

theorem call_sound {a : α} {K : β → Prop} (v : c.Valid) (h : c.call a K) :
    ∃ b, c.post a b ∧ K b := by
  obtain ⟨b, hb⟩ := v a h.1
  exact ⟨b, hb, h.2 b hb⟩

theorem call_mono {a : α} {P Q : β → Prop}
    (h : c.call a P) (next : ∀ b, P b → Q b) : c.call a Q :=
  ⟨h.1, fun b hb => next b (h.2 b hb)⟩

/-- The witness must come from the implementation whose refinement was
checked. Logical validity alone would only give a permitted result. -/
theorem call_run {run : α → β → Prop} (refines : c.Refines run)
    (total : ∀ a, c.pre a → ∃ b, run a b)
    {a : α} {K : β → Prop} (h : c.call a K) : ∃ b, run a b ∧ K b := by
  obtain ⟨b, ok⟩ := total a h.1
  exact ⟨b, ok, h.2 b (refines a b h.1 ok)⟩

variable {γ : Type}

/-- The next call must accept every permitted intermediate result. -/
def andThen (next : Contract β γ) : Contract α γ where
  pre a := c.call a next.pre
  post a z := ∃ b, c.post a b ∧ next.post b z

theorem call_andThen (next : Contract β γ) (a : α) (K : γ → Prop) :
    (c.andThen next).call a K ↔ c.call a (fun b => next.call b K) := by
  constructor
  · intro h
    exact ⟨h.1.1, fun b hb => ⟨h.1.2 b hb, fun z hz => h.2 z ⟨b, hb, hz⟩⟩⟩
  · intro h
    refine ⟨⟨h.1, fun b hb => (h.2 b hb).1⟩, ?_⟩
    rintro z ⟨b, hb, hz⟩
    exact (h.2 b hb).2 z hz

end Contract
end Svr.Spec
