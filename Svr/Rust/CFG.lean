import Svr.Rust.Scalar

/-! Indexed normal control flow. A marker refers to a separate proof table.
No predicate, proof script, WP or resource logic occurs in executable Rust. -/
namespace Svr.Rust
open Lean

structure Point where
  block : Nat
  statement : Nat
  deriving DecidableEq, Repr, ToExpr

instance : ToString Point := ⟨fun p => s!"bb{p.block}[{p.statement}]"⟩

structure Place where
  holder : Option Nat
  offset : Nat
  deriving ToExpr, BEq

inductive PlaceExpr (α : Type) where
  | num (n : Int)
  | read (place : Place)
  | bin (op : α) (left right : PlaceExpr α)
  deriving ToExpr

abbrev Operand := PlaceExpr TestOp

inductive Argument where
  | value (operand : Operand)
  | mutable (holder width : Nat)
  deriving ToExpr

inductive Destination where
  | value (place : Place)
  | reference (holder : Nat)
  deriving ToExpr

inductive Local where
  | slots (base width : Nat)
  | pointer (holder : Nat)
  deriving DecidableEq, ToExpr, Repr

inductive Statement where
  | live (place : Local)
  | dead (place : Local)
  | nop
  | assign (dest : Place) (values : List Operand)
  | arithmetic (dest : Place) (op : Arithmetic) (lhs rhs : Operand) (withOverflow : Bool)
  | borrow (loan holder : Nat) (source : Place) (width : Nat)
  | raw (holder : Nat) (source : Place)
  | recover (src dst : Nat)
  | transfer (src dst : Nat)
  | marker (site : Nat)
  deriving ToExpr

inductive Terminator where
  | ret
  | unreachable
  | jump (target : Nat)
  | assert (test : Operand) (target : Nat)
  | switch (value : Operand) (cases : List (Int × Nat)) (fallback : Nat)
  | call (target : Nat) (args : List Argument) (dest : Destination) (next : Nat)
  deriving ToExpr

def Terminator.successors : Terminator → List Nat
  | .ret | .unreachable => []
  | .jump n | .assert _ n | .call _ _ _ n => [n]
  | .switch _ cases fallback => fallback :: cases.map Prod.snd

structure BasicBlock where
  statements : List Statement
  terminator : Terminator
  deriving ToExpr

structure Root where
  holder : Nat
  base : Nat
  width : Nat
  deriving ToExpr, BEq

structure Layout where
  inputs : List Range
  outputs : List Range
  roots : List Root
  returnsRef : Bool
  deriving ToExpr, BEq

def Layout.tail (l : Layout) : List Nat :=
  l.roots.flatMap fun r => (List.range r.width).map (r.base + ·)

def Layout.resultWidth (l : Layout) := l.outputs.length - l.tail.length

structure CFG where
  layout : Layout
  locals : List Range
  blocks : List BasicBlock
  deriving ToExpr

/-- Locals without storage markers remain allocated for the whole call. -/
def CFG.managed (t : CFG) : List Local :=
  (t.blocks.flatMap fun block => block.statements.filterMap fun
    | .live place | .dead place => some place
    | _ => none).eraseDups

def CFG.pointValid (t : CFG) (p : Point) : Bool :=
  match t.blocks[p.block]? with
  | some b => p.statement ≤ b.statements.length
  | none => false

def CFG.statementAt (t : CFG) (p : Point) : Option Statement := do
  let b ← t.blocks[p.block]?
  b.statements[p.statement]?

end Svr.Rust
