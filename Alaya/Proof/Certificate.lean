import Alaya.Syntax.Raw

namespace Alaya

/-- A proof proposal supplied by a client. The target is supplied independently. -/
inductive Certificate where
  | useFact (id : Id)
  deriving Repr, BEq

end Alaya
