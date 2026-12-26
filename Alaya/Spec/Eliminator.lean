import Alaya.Syntax.Raw

namespace Alaya

/-- A cases operator passes the original fields. A fold replaces direct recursive
fields with their results. Both take handlers first and the scrutinee last. -/
inductive Elimination where
  | cases
  | fold
  deriving Repr, BEq

/-- An adapter for a registered datatype. Type arguments to the eliminator are
the datatype's arguments followed by the result type. -/
structure Eliminator where
  typeId : Id
  constructors : List Id
  operator : Id
  kind : Elimination
  deriving Repr

end Alaya
