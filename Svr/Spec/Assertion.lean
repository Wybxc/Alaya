import Svr.Semantics.Scalar

/-! One assertion language. A proof point uses source places and ghost
expressions, a checked view uses field indices and resolved expressions.
No term here can mutate a place or manufacture a lifetime event. -/
namespace Svr.Spec
open Svr.Rust Svr.Semantics

inductive Formula (P V : Type) where
  | emp
  | pure (claim : V)
  | own (place : P)
  | pointsTo (place : P) (value : V)
  /-- The first cell determines the existential witness. Its slot is
  available as the bound value throughout the body. -/
  | existsAt (place : P) (body : Formula P V)
  | sep (left right : Formula P V)
  | either (left right : Formula P V)
  deriving Lean.ToExpr, BEq

abbrev SpatialFormula := Formula Nat Scalar

namespace Formula
variable {P V Q W : Type}

def resolve (place : P → Except String Q) (term : V → Except String W) :
    Formula P V → Except String (Formula Q W)
  | .emp => return .emp
  | .pure p => return .pure (← term p)
  | .own x => return .own (← place x)
  | .pointsTo x v => return .pointsTo (← place x) (← term v)
  | .existsAt x p => return .existsAt (← place x) (← p.resolve place term)
  | .sep l r => return .sep (← l.resolve place term) (← r.resolve place term)
  | .either l r => return .either (← l.resolve place term) (← r.resolve place term)

/-- The footprint is independent of which logical alternative holds.
Permuting fields does not change their identity. -/
def keys : Formula P V → List P
  | .emp | .pure _ => []
  | .own i | .pointsTo i _ => [i]
  | .existsAt i p => i :: p.keys
  | .sep l r => l.keys ++ r.keys
  | .either l _ => l.keys

def balanced : SpatialFormula → Bool
  | .emp | .pure _ | .own _ | .pointsTo .. => true
  | .existsAt _ p => p.balanced
  | .sep p q => p.balanced && q.balanced
  | .either p q => p.balanced && q.balanced && decide (p.keys.Perm q.keys)

def check (p : SpatialFormula) : Except String Unit := do
  unless p.balanced do throw "spatial alternatives require the same footprint"
  unless p.keys.Nodup do throw "separated assertions overlap on the same field"

/-- These are the *mathematical* subgoals of the spatial proof. They
never establish physical ownership. See Spatial.View.realize. -/
def holds (s : Values) : SpatialFormula → Prop
  | .emp | .own _ => True
  | .pure p => p.eval s = 1
  | .pointsTo i v => s i = v.eval s
  | .existsAt _ p => p.holds s
  | .sep p q => p.holds s ∧ q.holds s
  | .either p q => p.holds s ∨ q.holds s

end Formula

end Svr.Spec
