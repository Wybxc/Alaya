import Svr.Rust
import Svr.Semantics.Scalar
import Alaya.Language.Wire

/-! Hints are indexed by program points. The machine does not depend on this table. -/
namespace Svr.Spec
open Svr.Rust Svr.Semantics Alaya

inductive ProofExpression where
  | auto
  | hole
  | exact (fact : Operand)
  | rule (name : String) (args : List Operand) (premises : List (Option Operand))
  deriving Lean.ToExpr

structure ProofSite where
  point : Point
  visible : List Place
  steps : List (Option Operand × ProofExpression)
  deriving Lean.ToExpr

structure LogicalApplication where
  owner : String
  theoremId : String
  args : List Scalar
  expected : Option Language.Law

end Svr.Spec
