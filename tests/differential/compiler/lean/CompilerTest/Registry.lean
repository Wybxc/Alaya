import Lean
import Alaya.Language.Audit

/-! Typed output of Rust trait selection. These declarations carry no proof.
The tree interpreter and the borrow semantics give them meaning separately. -/
namespace CompilerTest.Model

inductive Shape where
  | int
  | nat
  | expr
  | pair (left right : Shape)
  | loan (value : Shape)
  deriving DecidableEq, Lean.FromJson, Lean.ToExpr

structure Case where
  concrete : String
  logical : String
  fields : Nat
  deriving DecidableEq, Lean.FromJson, Lean.ToExpr

inductive Projection where
  | integer
  | natural
  | deref
  | product
  | loan
  | cases (rows : List Case)
  deriving DecidableEq, Lean.FromJson, Lean.ToExpr

inductive Ownership where
  | value
  | boxed
  | exclusive
  deriving DecidableEq, Lean.FromJson, Lean.ToExpr

structure Declaration where
  model : Shape
  projection : Projection
  ownership : Ownership
  deriving DecidableEq, Lean.FromJson, Lean.ToExpr

structure Registry where
  integer : Declaration
  small : Declaration
  index : Declaration
  boxed : Declaration
  tree : Declaration
  word : Declaration
  pair : Declaration
  fieldLoan : Declaration
  pairLoan : Declaration
  deriving Lean.FromJson, Lean.ToExpr

def selected : Registry := by_elab
  let .ok json := Lean.Json.parse (include_str "../../fixtures/models.json")
    | throwError "malformed model registry"
  let .ok r := Lean.fromJson? (α := Registry) json
    | throwError "invalid type or predicate in the model registry"
  return Lean.toExpr r

end CompilerTest.Model
