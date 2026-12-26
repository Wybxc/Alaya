import Alaya.Syntax.Raw

/-! Proof steps that a search procedure can propose for replay. -/

namespace Alaya

inductive Certificate where
  | useFact (id : Id)
  | pair (left right : Certificate)
  deriving Repr

end Alaya
