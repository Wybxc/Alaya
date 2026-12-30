import Svr.Spec.PredicateSite
import Svr.Spec.Assertion
import Alaya.Language.IR

/-! Hints are indexed by program points. The machine does not depend on this table. -/
namespace Svr.Spec
open Svr.Rust Alaya

/-- Proofs may use mathematical arithmetic on the places available at a marker. -/
abbrev ProofTerm := PlaceExpr Op

abbrev ProofFormula := Formula Place ProofTerm

inductive ProofExpression where
  | lemma (owner law : String) (args premises : List ProofTerm)
  | checkpoint (claim : Use Place ProofTerm) (rules : List Member)
  | spatial (view : ProofFormula)
  | derive (owner law : String) (args : List ProofFormula) (goal : ProofFormula)
  | invariant (view : ProofFormula)
  | decreases (rank : ProofTerm)
  | auto
  | hole
  | exact (fact : ProofTerm)
  | rule (name : String) (args : List ProofTerm) (premises : List (Option ProofTerm))
  deriving Lean.ToExpr

/-- Spatial inputs are occurrences in a single marker. The old handles
range over the places, fresh outputs start at places.length in ABI order.
The target is the linked import slot resolved from the Rust function item. -/
structure CallProof where
  slot : Nat
  places : List Place
  inputs : List Nat
  returned : List Nat
  deriving Lean.ToExpr

structure ProofSite where
  point : Point
  visible : List Place
  steps : List (Option ProofTerm × ProofExpression)
  call : Option CallProof := none
  predicate : Option (PredicateSite Place ProofTerm) := none
  deriving Lean.ToExpr

structure LogicalApplication where
  owner : String
  theoremId : String
  args : List Scalar
  expected : Option Language.Law

end Svr.Spec
