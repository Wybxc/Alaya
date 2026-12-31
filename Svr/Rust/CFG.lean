import Svr.Rust.Scalar
import Svr.Rust.Types

/-! Indexed normal control flow. Borrow and marker sites are identified by position.
No predicate, proof script, WP or resource logic occurs in executable Rust. -/
namespace Svr.Rust
open Lean

structure Point where
  block : Nat
  statement : Nat
  deriving DecidableEq, Repr, ToExpr

instance : ToString Point := ⟨fun p => s!"bb{p.block}[{p.statement}]"⟩

inductive Projection where
  | deref
  | field (index : Nat)
  deriving DecidableEq, ToExpr, Repr

structure Place where
  «local» : Nat
  projection : List Projection := []
  deriving DecidableEq, ToExpr, Repr

def Place.direct (h : Nat) : Place := ⟨h,[]⟩
def Place.indirect (h : Nat) : Place := ⟨h,[.deref]⟩
def Place.field (p : Place) (i : Nat) : Place := {p with projection := p.projection ++ [.field i]}

/-- Proof terms can observe places. Only an executable operand can
invalidate the source of a read. -/
inductive OperandPlace where
  | copy (source : Place)
  | move (source : Place)
  deriving ToExpr

def OperandPlace.place : OperandPlace → Place
  | .copy p | .move p => p

inductive PlaceExpr (α : Type) (source : Type := Place) where
  | unit
  | num (n : Int)
  | read (place : source)
  | bin (op : α) (left right : PlaceExpr α source)
  deriving ToExpr

abbrev Operand := PlaceExpr TestOp OperandPlace

inductive Argument where
  | value (operand : Operand)
  | loan (holder : Nat) (shared : Bool)
  deriving ToExpr

inductive Destination where
  | value (place : Place)
  | reference (holder : Nat)
  deriving ToExpr

inductive Statement where
  | live (id : Nat)
  | dead (id : Nat)
  | nop
  | assign (dest : Place) (values : List Operand)
  | sliceLen (dest : Place) (holder : Nat)
  | loadIndex (dest : Place) (holder : Nat) (index : Operand)
  | storeIndex (holder : Nat) (index value : Operand)
  | arithmetic (dest : Place) (op : Arithmetic) (lhs rhs : Operand) (withOverflow : Bool)
  | borrow (holder : Nat) (source : Place)
  | raw (holder : Nat) (source : Place)
  | recover (src dst : Nat)
  | transfer (src dst : Nat)
  | marker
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

structure CFG where
  signature : Signature
  locals : List RustType
  blocks : List BasicBlock
  deriving ToExpr

def CFG.declarations (t : CFG) := t.signature.result :: (t.signature.parameters ++ t.locals)

/-- Locals without storage markers remain allocated for the whole call. -/
def CFG.managed (t : CFG) : List Nat :=
  (t.blocks.flatMap fun block => block.statements.filterMap fun
    | .live id | .dead id => some id
    | _ => none).eraseDups

def CFG.pointValid (t : CFG) (p : Point) : Bool :=
  match t.blocks[p.block]? with
  | some b => p.statement ≤ b.statements.length
  | none => false

def CFG.statementAt (t : CFG) (p : Point) : Option Statement := do
  let b ← t.blocks[p.block]?
  b.statements[p.statement]?

end Svr.Rust
