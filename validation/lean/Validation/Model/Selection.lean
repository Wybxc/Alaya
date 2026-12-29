import Lean
import Alaya.Library.Collections
import Alaya.Protocol.Proof

/-! Instance identities select a dictionary. Its mathematical members and
the shared postcondition use the same checked Alaya denotation as proofs. -/
namespace Svr.Model.Selection
open Alaya Alaya.Proof

local instance : Lean.FromJson SpecFn := ⟨Protocol.decodeDefinition⟩

inductive Footprint where
  | fieldOf
  | value
  deriving Lean.FromJson, Lean.ToExpr, DecidableEq

structure Dictionary where
  traitId : String
  implId : String
  footprint : Footprint
  inputs : List Nat
  members : List SpecFn
  ensures : SpecFn
  deriving Lean.FromJson, Lean.ToExpr

structure Instances where
  first : Dictionary
  larger : Dictionary
  combine : Dictionary
  deriving Lean.FromJson, Lean.ToExpr

def instances : Instances := by_elab
  let .ok json := Lean.Json.parse (include_str "../../../fixtures/selectors.json")
    | throwError "malformed selector specifications"
  let .ok ds := Lean.fromJson? (α := Instances) json
    | throwError "invalid selector dictionary"
  return Lean.toExpr ds

/-- The compiler derives these records from resolved methods and their
forwarding MIR. The authoring macro cannot nominate its own runtime target. -/
structure Call where
  traitId : String
  implId : String
  method : String
  inputs : List String
  result : String
  target : String
  deriving Lean.FromJson, Lean.ToExpr

def dispatch : List Call := by_elab
  let .ok json := Lean.Json.parse (include_str "../../../fixtures/dispatch.json")
    | throwError "malformed compiler dispatch"
  let .ok calls := Lean.fromJson? (α := List Call) json
    | throwError "invalid compiler dispatch"
  return Lean.toExpr calls

abbrev Accepts := Int → Int → Int → Prop

inductive Service where
  | first
  | larger
  | combine

def Service.implementation : Service → String
  | .first => "contracts::selectors::First"
  | .larger | .combine => "contracts::selectors::Larger"

def Service.symbol : Service → String
  | .first => "borrowing::first"
  | .larger => "borrowing::larger_mut"
  | .combine => "limits::maximum"

/-- Identity includes the trait and the chosen Rust implementation. Two
methods may have members with identical local names and different types. -/
def bound (calls : List Call) (s : Service) (d : Dictionary) : Bool := Id.run do
  let [m] := d.members | return false
  let (owner, method, arity, footprint) := match s with
    | .first | .larger => ("Select", "select", 3, Footprint.fieldOf)
    | .combine => ("Combine", "combine", 2, Footprint.value)
  if footprint == .fieldOf && d.ensures != instances.first.ensures then return false
  let [c] := calls.filter fun c =>
    c.traitId == d.traitId && c.implId == d.implId && c.method == method
    | return false
  let (args, result) := match footprint with
    | .fieldOf => (["&mut (i32,i32)"], "&mut i32")
    | .value => (["i32", "i32"], "i32")
  return c.inputs == args && c.result == result && c.target == s.symbol &&
    d.traitId == "contracts::selectors::" ++ owner && d.implId == s.implementation &&
    d.footprint == footprint && d.inputs == [0,1] &&
    m.id == owner ++ ".accepts" && m.typeParams == 0 && m.args == List.replicate arity (.con "Int") &&
    m.result == .prop && d.ensures.id == owner ++ "." ++ method

def meaning (s : Service) (d : Dictionary) (calls : List Call := dispatch) : Option Accepts := do
  guard (bound calls s d)
  (Collections.lib.interpret d.members d.ensures
    (Integers.int ⇒ᵀ Integers.int ⇒ᵀ Integers.int ⇒ᵀ .prop)).toOption

/-- Leave conversion of the closed library to the kernel. Elaborator
unification would traverse the same dependent terms a second time. -/
private def byReduction : Lean.Elab.Tactic.TacticM Unit := do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let some (_, _, rhs) := (← goal.getType).eq? | throwError "expected an equality"
  goal.assign (← Lean.Meta.mkEqRefl rhs)

theorem first_meaning : meaning .first instances.first = some (fun x _ z => z = x) := by
  run_tac byReduction

theorem larger_meaning :
    meaning .larger instances.larger = some (fun x y z => Int.le x z ∧ Int.le y z) := by
  run_tac byReduction

theorem combine_meaning :
    meaning .combine instances.combine = some (fun x y z => Int.le x z ∧ Int.le y z) := by
  run_tac byReduction

/-- Matching the same mathematical bound does not make two dictionaries
interchangeable, even when both are implemented by the same Rust type. -/
theorem wrong_trait : meaning .larger instances.combine = none := by
  run_tac byReduction

/-- A true ghost formula cannot authorize a different runtime function. -/
theorem wrong_target :
    meaning .larger instances.larger
      (dispatch.map fun c => {c with target := Service.first.symbol}) = none := by
  run_tac byReduction

theorem ambiguous_dispatch :
    meaning .first instances.first (dispatch ++ dispatch) = none := by
  run_tac byReduction

end Svr.Model.Selection
