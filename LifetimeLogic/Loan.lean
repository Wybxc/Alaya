import Lean.ToExpr

/-! An allocation carries a generation independently of compiler loan
identifiers. A permission records the reserved footprint and its current
view. Narrowing the view leaves the reservation in place. -/
namespace LifetimeLogic

structure Region where
  allocation : Nat
  generation : Nat
  deriving DecidableEq, Repr

structure Span where
  base : Nat
  width : Nat
  deriving DecidableEq, Repr, Lean.ToExpr

def Span.overlaps (a b : Span) : Bool :=
  a.base < b.base + b.width && b.base < a.base + a.width

inductive Token where
  | input (id : Nat)
  | loan (id : Nat)
  | projection (id : Nat)
  deriving DecidableEq, Repr, Lean.ToExpr

structure Permission where
  token : Token
  parent : Option Token
  holder : Nat
  footprint : Span
  view : Span
  ready : Bool
  readOnly : Bool
  deriving DecidableEq, Repr, Lean.ToExpr

abbrev Permissions := List Permission

end LifetimeLogic
