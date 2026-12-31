import Svr.Rust

/-! The only additional syntax needed at a MIR point is a projection
into mathematical arguments of exported Alaya definitions. The verifier
does not serialize a second assertion grammar for user predicates. -/
namespace Svr.Spec
open Svr.Rust

structure Member where
  owner : String
  name : String
  deriving DecidableEq, Lean.ToExpr

inductive Observation (L E : Type) where
  | cells (slice : L)
  | buffer (element : ScalarType)
  | array (element : ScalarType)
  | member (offset : Nat) (field : ScalarType)
  | allocation (type : ScalarType)
  | length (slice : L)
  | ghost (name : String)
  | result
  | unwound
  | resultOrZero (field : Option Nat)
  | resultField (index : Nat)
  | finalValue (term : E)
  | value (term : E)
  deriving Lean.ToExpr

structure Use (L E : Type) where
  fn : Member
  args : List (Observation L E)
  deriving Lean.ToExpr

inductive PredicateClaim (L E : Type) where
  | contract (binders : List String) (pre post : Use L E)
  | invariant (binders : List String) (inv : Use L E) (measure : Option (Use L E))
  deriving Lean.ToExpr

structure PredicateSite (L E : Type) where
  claim : PredicateClaim L E
  rules : List Member
  deriving Lean.ToExpr

def PredicateSite.header {L E} (p : PredicateSite L E) := match p.claim with
  | .invariant .. => true
  | _ => false

def PredicateSite.applications {L E} (p : PredicateSite L E) : List (Use L E) :=
  match p.claim with
  | .contract _ f g => [f,g]
  | .invariant _ f g => f :: g.toList

def PredicateSite.libraries {L E} (p : PredicateSite L E) : List String :=
  p.applications.map (·.fn.owner) ++ p.rules.map Member.owner

/-- A final field requires a postcondition, even for a unit return.
The result itself also requires an observable scalar return. -/
def Use.resolve (app : Use Place (PlaceExpr Op))
    (slice : Place → Except String (Nat × Nat))
    (load : PlaceExpr Op → Except String Scalar) (outputWidth : Option Nat := none)
    (mayUnwind : Bool := false) :
    Except String (Use Nat Scalar) := do
  let args ← app.args.mapM fun a => do
    match a with
    | .allocation ty => return Observation.allocation ty
    | .member off ty => return Observation.member off ty
    | .buffer t => return Observation.buffer t
    | .array t => return Observation.array t
    | .cells i => return Observation.cells (← slice i).1
    | .length i => return .length (← slice i).2
    | .ghost name => return .ghost name
    | .finalValue t =>
      unless outputWidth.isSome do throw "final_value requires a postcondition"
      return .finalValue (← load t)
    | .value t => return .value (← load t)
    | .unwound =>
      unless mayUnwind && outputWidth.isSome do throw "unwound() requires a may_unwind postcondition"
      return .unwound
    | .resultOrZero field =>
      if let some i := field then
        unless mayUnwind && outputWidth.any (i+1 < ·) do
          throw "result_or_zero field outside the may_unwind result"
      else unless mayUnwind && outputWidth == some 2 do
        throw "result_or_zero() requires a scalar may_unwind postcondition"
      return .resultOrZero field
    | .resultField i =>
      if mayUnwind then throw "use result_or_zero(result.field) with unwound() in a spatial postcondition"
      let some n := outputWidth | throw "result field requires a postcondition"
      unless i < n do throw "result field outside the returned value"
      return .resultField i
    | .result =>
      if mayUnwind then throw "use result_or_zero() with unwound() in a spatial postcondition"
      unless outputWidth == some 1 do throw "result requires a scalar postcondition"
      return .result
  return ⟨app.fn,args⟩

def PredicateSite.resolve (p : PredicateSite Place (PlaceExpr Op))
    (slice : Place → Except String (Nat × Nat))
    (load : PlaceExpr Op → Except String Scalar) (sig : Svr.Rust.Signature) :
    Except String (PredicateSite Nat Scalar) := do
  let claim : PredicateClaim Nat Scalar ← match p.claim with
    | .contract names f g => do
        pure (.contract names (← f.resolve slice load) (← g.resolve slice load (some sig.resultWidth) sig.mayUnwind))
    | .invariant names f g => do
        pure (.invariant names (← f.resolve slice load) (← g.mapM (·.resolve slice load)))
  return ⟨claim,p.rules⟩

end Svr.Spec
