import Alaya.Syntax.Raw

/-! An independent target or a pair of simultaneous proof obligations. -/

namespace Alaya

/-- A conjunction of obligations at the meta level. -/
inductive Goal where
  | atom (target : Raw)
  | both (left right : Goal)
  deriving Repr

end Alaya
