import Alaya.Library.Connectives
import Alaya.Module.Registry

/-! Higher-order logic over any interpretation of type constructors. -/

namespace Alaya.HOL

/-- Add quantifiers, equality, truth, conjunction and implication to any model. -/
def entries {S : TypeSig} (I : TypeInterp S) : List (Entry I) := [
  ⟨⟨"Forall", "forall", "Alaya.Logic.all", 1, (.param 0 ⇒ᵀ .prop) ⇒ᵀ .prop⟩,
    fun η => Logic.all (η 0)⟩,
  ⟨⟨"Exists", "exists", "Exists", 1, (.param 0 ⇒ᵀ .prop) ⇒ᵀ .prop⟩,
    fun η => @Exists (η 0)⟩,
  ⟨⟨"Eq", "eq", "Eq", 1, .param 0 ⇒ᵀ .param 0 ⇒ᵀ .prop⟩,
    fun η => @Eq (η 0)⟩,
  ⟨⟨"True", "true", "True", 0, .prop⟩, fun _ => True⟩,
  ⟨⟨"And", "and", "And", 0, .prop ⇒ᵀ .prop ⇒ᵀ .prop⟩, fun _ => And⟩,
  ⟨⟨"Imp", "implies", "Alaya.Logic.implies", 0, .prop ⇒ᵀ .prop ⇒ᵀ .prop⟩, fun _ => Logic.implies⟩
]

/-- Logic alone, with no domain-specific type constructors. -/
def lib : Library TypeInterp.empty := ⟨entries _⟩

end Alaya.HOL
