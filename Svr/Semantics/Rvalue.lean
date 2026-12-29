import Svr.Semantics.Representation
import Svr.Semantics.Radium.Arithmetic

/-! The machine writes a wrapped word. The checked MIR form also writes
the hardware overflow bit, which can be inspected before an assert. -/
namespace Svr.Semantics
open Svr.Rust

inductive Rvalue where
  | fields (xs : List Scalar)
  | arithmetic (op : Arithmetic) (lhs rhs : Scalar) (withOverflow : Bool)
  deriving Lean.ToExpr

def Rvalue.store (s : Store) (types : List Range) : Rvalue → Option Store
  | .fields xs => materialize s xs types
  | .arithmetic op a b flag => do
    let ty :: _ := types | none
    let n := op.op.apply (a.eval s) (b.eval s)
    let (v, overflow) := ty.word.overflowing n
    storeValues (if flag then [v, if overflow then 1 else 0] else [v]) types

end Svr.Semantics
