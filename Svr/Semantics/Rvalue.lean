import Svr.Semantics.Storage
import Svr.Semantics.Radium.Arithmetic

/-! A decoded expression refers to a field of this activation. Each read
loads from the addressed allocation and validates the returned bytes. -/
namespace Svr.Semantics
open Svr.Rust

def Fields.load (h : Radium.Heap) (xs : Fields) (i : Nat) : Option Int := do
  (← xs[i]?).load h

def evaluate (h : Radium.Heap) (xs : Fields) : Scalar → Option Int
  | .num v => some v
  | .slot i => Fields.load h xs i
  | .bin op a b => do return op.apply (← evaluate h xs a) (← evaluate h xs b)

def operands (h : Radium.Heap) (xs : Fields) (args : List Scalar) : Option Values := do
  return ofFields (← args.mapM (evaluate h xs))

inductive Rvalue where
  | fields (xs : List Scalar)
  | arithmetic (op : Arithmetic) (lhs rhs : Scalar) (withOverflow : Bool)
  deriving Lean.ToExpr

def Rvalue.eval (h : Radium.Heap) (xs : Fields) (types : List ScalarType) :
    Rvalue → Option Values
  | .fields es => operands h xs es
  | .arithmetic op a b flag => do
    let ty :: _ := types | none
    let n := op.op.apply (← evaluate h xs a) (← evaluate h xs b)
    let (v, overflow) := ty.word.overflowing n
    return ofFields (if flag then [v, if overflow then 1 else 0] else [v])

end Svr.Semantics
