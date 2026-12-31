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
  | outcome (dest : Place) (flag dispatch cleanup : Nat)
  deriving ToExpr

inductive IndexBase where
  | slice (holder : Nat)
  | element (holder : Nat)
  | buffer (pointer : Place)
  deriving ToExpr

inductive Statement where
  | live (id : Nat)
  | dead (id : Nat)
  | nop
  | assign (dest : Place) (values : List Operand)
  | isNull (dest source : Place)
  | castPointer (dest source : Place)
  | isSome (dest source : Place)
  | readMember (dest owner : Place) (offset : Nat) (field : RustType)
  | storeMember (owner : Place) (offset : Nat) (field : RustType) (value : Operand)
  | sliceLen (dest : Place) (holder : Nat)
  | loadIndex (dest : Place) (base : IndexBase) (index : Operand)
  | storeIndex (base : IndexBase) (index value : Operand)
  | arithmetic (dest : Place) (op : Arithmetic) (lhs rhs : Operand) (withOverflow : Bool)
  | borrow (holder : Nat) (source : Place)
  | lendIndex (holder root : Nat) (base : IndexBase) (index : Operand)
  | borrowPrefix (holder source : Nat)
  | pack (holder : Nat)
  | unpack (source holder : Nat)
  | raw (holder : Nat) (source : Place)
  | recover (src dst : Nat)
  | transfer (src dst : Nat)
  | marker
  deriving ToExpr

inductive Terminator where
  | ret
  | resume
  | unreachable
  | jump (target : Nat)
  | allocArray (element : ScalarType) (count : Operand) (dest : Place) (target : Nat)
  | copyArray (src dst : Place) (count : Operand) (target : Nat)
  | freeArray (element : ScalarType) (pointer : Place) (count : Operand) (target : Nat)
  | atomicLoad (holder : Nat) (dest : Place) (next : Nat)
  | atomicRmw (op : Rmw) (holder : Nat) (value : Operand) (dest : Place) (next : Nat)
  | atomicStore (holder : Nat) (value : Operand) (next : Nat)
  | newBox (value : Operand) (dest : Place) (target : Nat)
  | drop (place : Place) (target : Nat)
  | destroy (callee : Nat) (place : Place) (target : Nat)
  | loadMember (owner : Place) (offset : Nat) (field : RustType) (dest : Place) (target : Nat)
  | assert (test : Operand) (target : Nat)
  | switch (value : Operand) (cases : List (Int × Nat)) (fallback : Nat)
  | call (target : Nat) (args : List Argument) (dest : Destination) (next : Nat)
  deriving ToExpr

def Terminator.successors : Terminator → List Nat
  | .ret | .resume | .unreachable => []
  | .call _ _ (.outcome _ _ dispatch _) n => [n,dispatch]
  | .allocArray _ _ _ n | .freeArray _ _ _ n | .copyArray _ _ _ n => [n]
  | .atomicLoad _ _ n | .atomicStore _ _ n | .atomicRmw _ _ _ _ n => [n]
  | .newBox _ _ n | .drop _ n | .destroy _ _ n | .loadMember _ _ _ _ n | .jump n | .assert _ n | .call _ _ _ n => [n]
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

/-- Only allow the temporary duplicate between the two steps of a
field transfer. A take clears the source immediately. A drop checks the
old value before the write. No other instruction can see both owners. -/
def CFG.ownerRead (t : CFG) (owner : Place) (off : Nat) (field : RustType)
    (dest : Place) (next : Nat) : Bool :=
  match t.blocks[next]? with
  | some ⟨[.storeMember p k ty (.num 0)],.jump _⟩ =>
    p == owner && k == off && ty == field
  | some ⟨[],.drop dst after⟩ =>
    -- When the drop can actually free the old allocation, its dangling
    -- field must be overwritten before the enclosing object is observed.
    dst == dest && (!field.ownsHeap || match t.blocks[after]? with
      | some ⟨.storeMember p k ty _ :: _,_⟩ => p == owner && k == off && ty == field
      | _ => false)
  | _ => false

/-- Check the reverse edge too. A branch cannot enter midway through
a transfer, skip its null check or clear a different field. -/
private def CFG.previous? (t : CFG) (block : Nat) : Option (BasicBlock × Nat) := do
  guard (block != 0)
  let [prev] := t.blocks.zipIdx.filter (fun (b,_) => b.terminator.successors.contains block)
    | none
  return prev

/-- The assignment completing an in-place drop has a single incoming
edge. No other path may use the same assignment to skip a destructor. -/
def CFG.replacement (t : CFG) (pc : Point) (place : Place) : Bool := Id.run do
  if pc.statement != 0 then return false
  let some (prev,_) := t.previous? pc.block | return false
  let .destroy _ dst _ := prev.terminator | return false
  return dst == place

def CFG.ownerWrite (t : CFG) (block : Nat) (owner : Place) (off : Nat)
    (field : RustType) : Bool := Id.run do
  let some (prev,i) := t.previous? block | return false
  let paired := fun (p : Place) (k : Nat) (ty : RustType) => p == owner && k == off && ty == field
  match prev.terminator with
  | .loadMember p k ty _ _ => return paired p k ty
  | .drop dst _ =>
    let some (src,_) := t.previous? i | return false
    let .loadMember p k ty d _ := src.terminator | return false
    return prev.statements.isEmpty && paired p k ty && dst == d
  | _ => return false

end Svr.Rust
