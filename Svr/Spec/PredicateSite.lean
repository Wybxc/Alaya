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
  | length (slice : L)
  | ghost (name : String)
  | result
  | value (term : E)
  deriving Lean.ToExpr

structure Use (L E : Type) where
  fn : Member
  args : List (Observation L E)
  deriving Lean.ToExpr

inductive PredicateClaim (L E : Type) where
  | contract (binders : List String) (pre post : Use L E)
  | invariant (binders : List String) (inv measure : Use L E)
  | checkpoint (assertion : Use L E)
  deriving Lean.ToExpr

structure PredicateSite (L E : Type) where
  claim : PredicateClaim L E
  rules : List Member
  deriving Lean.ToExpr

def PredicateSite.header {L E} (p : PredicateSite L E) := match p.claim with
  | .invariant .. => true
  | _ => false

def PredicateSite.libraries {L E} (p : PredicateSite L E) : List String :=
  let more := p.rules.map Member.owner
  match p.claim with
  | .contract _ f g | .invariant _ f g => f.fn.owner :: g.fn.owner :: more
  | .checkpoint f => f.fn.owner :: more

/-- Check every projection, including those in a postcondition, in the
scope of its marker. Only the output can refer to the returned value. -/
def PredicateSite.resolve (p : PredicateSite Place (PlaceExpr Op))
    (slice : Place → Except String (Nat × Nat))
    (load : PlaceExpr Op → Except String Scalar) (resultWidth : Nat) :
    Except String (PredicateSite Nat Scalar) := do
  let resolve (post : Bool) (app : Use Place (PlaceExpr Op)) : Except String (Use Nat Scalar) := do
    let args ← app.args.mapM fun a => do
      match a with
      | .cells i => return Observation.cells (← slice i).1
      | .length i => return .length (← slice i).2
      | .ghost name => return .ghost name
      | .value t => return .value (← load t)
      | .result =>
        unless post && resultWidth == 1 do throw "result requires a scalar postcondition"
        return .result
    return ⟨app.fn,args⟩
  let claim : PredicateClaim Nat Scalar ← match p.claim with
    | .contract names f g => do pure (.contract names (← resolve false f) (← resolve true g))
    | .invariant names f g => do pure (.invariant names (← resolve false f) (← resolve false g))
    | .checkpoint f => do pure (.checkpoint (← resolve false f))
  return ⟨claim,p.rules⟩

end Svr.Spec
