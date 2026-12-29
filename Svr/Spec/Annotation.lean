import Svr.Rust
import Alaya.Language.IR

/-! Hints are indexed by program points. The machine does not depend on this table. -/
namespace Svr.Spec
open Svr.Rust Alaya

/-- Proofs may use mathematical arithmetic on the places available at a marker. -/
abbrev ProofTerm := PlaceExpr Op

inductive ProofExpression where
  | auto
  | hole
  | exact (fact : ProofTerm)
  | rule (name : String) (args : List ProofTerm) (premises : List (Option ProofTerm))
  deriving Lean.ToExpr

structure ProofSite where
  point : Point
  visible : List Place
  steps : List (Option ProofTerm × ProofExpression)
  deriving Lean.ToExpr

structure LogicalApplication where
  owner : String
  theoremId : String
  args : List Scalar
  expected : Option Language.Law

end Svr.Spec
