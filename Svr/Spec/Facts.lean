import Svr.Rust.CFG

/-! Compiler observations indexed by the program points of one activation.
The runtime does not load this table. Each proof checks its correspondence
with the actual borrow instructions and replays its permission requests. -/
namespace Svr.Spec
open Svr.Rust Lean

structure Loan where
  id : Nat
  /-- Copies of a shared reference inherit their parent's protection.
  They have a checked live range but no separate compiler region. -/
  region : Option Nat
  issued : Point
  activation : Option Point
  ends : List Point
  deriving ToExpr

abbrev Schedule := List Loan

end Svr.Spec
