import Lean.ToExpr

/-! Data shared by MIR and its scalar evaluation. -/
namespace Svr.Rust
open Lean

structure Range where
  lo : Int
  hi : Int
  deriving ToExpr, BEq, DecidableEq

inductive Op where
  | add | sub | mul | eq | ne | lt | le | and | or
  deriving ToExpr, BEq

/-- Comparisons and boolean operations return a bit. Word arithmetic is
performed by its own typed instruction. -/
inductive TestOp where
  | eq | ne | lt | le | and | or
  deriving ToExpr, BEq

def TestOp.toOp : TestOp → Op
  | .eq => .eq
  | .ne => .ne
  | .lt => .lt
  | .le => .le
  | .and => .and
  | .or => .or

inductive Arithmetic where
  | add | sub | mul
  deriving ToExpr, BEq

def Arithmetic.op : Arithmetic → Op
  | .add => .add
  | .sub => .sub
  | .mul => .mul

inductive Scalar where
  | num (v : Int)
  | slot (i : Nat)
  | bin (op : Op) (a b : Scalar)
  deriving ToExpr, BEq

end Svr.Rust
