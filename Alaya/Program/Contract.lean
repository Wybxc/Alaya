/-! A relation may have many witnesses. Runtime realizations are judged on
all normal returns. A logical call additionally needs a witness commitment. -/
namespace Alaya.Program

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

end Contract
end Alaya.Program
