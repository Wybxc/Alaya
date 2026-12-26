import Alaya.Library.Types
import Alaya.Module.Registry

/-! Higher-order logic over the shared type table. -/

namespace Alaya.Prelude

def allP (A : Type) (p : A → Prop) : Prop := ∀ x, p x
def exP (A : Type) (p : A → Prop) : Prop := ∃ x, p x
def eqP (A : Type) (x y : A) : Prop := x = y
def impP (p q : Prop) : Prop := p → q

def logic : List (Entry model) := [
  ⟨⟨"Forall", "forall", "Alaya.Prelude.allP", 1, (.param 0 ⇒ᵀ .prop) ⇒ᵀ .prop⟩,
    fun η => allP (η 0)⟩,
  ⟨⟨"Exists", "exists", "Alaya.Prelude.exP", 1, (.param 0 ⇒ᵀ .prop) ⇒ᵀ .prop⟩,
    fun η => exP (η 0)⟩,
  ⟨⟨"Eq", "eq", "Alaya.Prelude.eqP", 1, .param 0 ⇒ᵀ .param 0 ⇒ᵀ .prop⟩,
    fun η => eqP (η 0)⟩,
  ⟨⟨"True", "true", "True", 0, .prop⟩, fun _ => True⟩,
  ⟨⟨"And", "and", "And", 0, .prop ⇒ᵀ .prop ⇒ᵀ .prop⟩, fun _ => And⟩,
  ⟨⟨"Imp", "implies", "Alaya.Prelude.impP", 0, .prop ⇒ᵀ .prop ⇒ᵀ .prop⟩, fun _ => impP⟩
]

def base : Library model := ⟨logic⟩

end Alaya.Prelude
