/-! Named Lean functions for binding forms that have no constant head.
A library can register either function under any object-language ID. -/

namespace Alaya.Logic

def all (A : Type) (p : A → Prop) : Prop := ∀ x, p x

def implies (p q : Prop) : Prop := p → q

end Alaya.Logic
