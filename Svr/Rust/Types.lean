import Lean.ToExpr

/-! The compiler reports the size and ABI alignment in bytes. Field order
is declaration order throughout, even for a Rust layout that reorders fields.
The integer kind remains distinguishable from its representation. -/
namespace Svr.Rust
open Lean

structure Layout where
  size : Nat
  align : Nat
  deriving DecidableEq, Repr, ToExpr

def Layout.valid (l : Layout) : Bool :=
  0 < l.align && l.align ≤ 2^29 && l.align &&& (l.align - 1) == 0 &&
    l.size % l.align == 0 && l.size < 2^63

inductive Integer where
  | u8 | u16 | u32 | u64 | u128 | usize
  | i8 | i16 | i32 | i64 | i128 | isize
  deriving DecidableEq, Repr, ToExpr

def Integer.signed : Integer → Bool
  | .u8 | .u16 | .u32 | .u64 | .u128 | .usize => false
  | _ => true

def Integer.bytes : Integer → Nat
  | .u8 | .i8 => 1
  | .u16 | .i16 => 2
  | .u32 | .i32 => 4
  | .u128 | .i128 => 16
  | _ => 8

/-- Validity belongs to the language, independently of any user clause. -/
inductive Validity where
  | integer
  | boolean
  | tag (variants : Nat)
  deriving DecidableEq, Repr, ToExpr

structure ScalarType where
  layout : Layout
  signed : Bool
  validity : Validity
  deriving DecidableEq, Repr, ToExpr

/-- A reference is returned as a field index only in the external value ABI. -/
def ScalarType.index (length : Nat) : ScalarType := ⟨⟨8,8⟩,false,.tag length⟩

inductive RustType where
  | int (layout : Layout) (kind : Integer)
  | bool (layout : Layout)
  | never (layout : Layout)
  | enumeration (layout : Layout) (path : String) (variants : Nat) (signed : Bool)
  | product (layout : Layout) (path : Option String) (fields : List (Nat × RustType))
  | pointer (layout : Layout) (raw : Bool) (pointee : RustType)
  deriving Repr, BEq, ToExpr

namespace RustType

def layout : RustType → Layout
  | .int l _ | .bool l | .never l | .enumeration l .. | .product l .. | .pointer l .. => l

def pointee? : RustType → Option RustType
  | .pointer _ _ t => some t
  | _ => none

def target (t : RustType) := t.pointee?.getD t

def reference : RustType → Bool
  | .pointer _ false _ => true
  | _ => false

def scalar? : RustType → Option ScalarType
  | .int l kind => some ⟨l,kind.signed,.integer⟩
  | .bool l => some ⟨l,false,.boolean⟩
  | .enumeration l _ n s => some ⟨l,s,.tag n⟩
  | _ => none

structure Leaf where
  offset : Nat
  type : ScalarType
  deriving DecidableEq, Repr, ToExpr

mutual
  def leaves : RustType → List Leaf
    | .product _ _ fields => leavesOf fields
    | t => (t.scalar?.map (Leaf.mk 0)).toList

  def leavesOf : List (Nat × RustType) → List Leaf
    | [] => []
    | (offset,f) :: fs =>
      (leaves f).map (fun leaf => {leaf with offset := offset + leaf.offset}) ++ leavesOf fs
end

def scalars (t : RustType) : List ScalarType := t.leaves.map Leaf.type

def field? (t : RustType) (index : Nat) : Option (Nat × Nat × RustType) := do
  let .product _ _ fields := t | none
  let (offset,field) ← fields[index]?
  let ordinal := ((fields.take index).map (fun (_, f) => f.leaves.length)).sum
  return (ordinal,offset,field)

private def fitsField (parent : Layout) (field : Nat × RustType) : Bool :=
  let child := field.2.layout
  field.1 + child.size ≤ parent.size && child.align ≤ parent.align && field.1 % child.align == 0

private def apart (a b : Nat × RustType) : Bool :=
  a.2.layout.size == 0 || b.2.layout.size == 0 ||
    a.1 + a.2.layout.size ≤ b.1 || b.1 + b.2.layout.size ≤ a.1

mutual
  def valid : RustType → Bool
    | .int l k => l.valid && l.size == k.bytes
    | .bool l => l.valid && l.size == 1
    | .never l => l.valid && l.size == 0
    | .enumeration l name n _ => l.valid && !name.isEmpty && 0 < n &&
        ((n == 1 && l.size == 0) || [1,2,4,8,16].contains l.size)
    | .product l name fs => l.valid && name.all (!·.isEmpty) && validFields l fs
    | .pointer l _ target => l == ⟨8,8⟩ && target.pointee?.isNone && valid target

  def validFields (l : Layout) : List (Nat × RustType) → Bool
    | [] => true
    | (off,t) :: fs =>
      fitsField l (off,t) && t.pointee?.isNone && valid t &&
      fs.all (apart (off,t)) && validFields l fs
end

end RustType

structure Root where
  holder : Nat
  base : Nat
  width : Nat
  deriving DecidableEq, ToExpr, Repr

structure Signature where
  parameters : List RustType
  result : RustType
  deriving BEq, ToExpr, Repr

namespace Signature

def inputs (l : Signature) := l.parameters.flatMap (·.target.scalars)

def roots (l : Signature) : List Root :=
  l.parameters.zipIdx.filterMap fun (ty,i) =>
    if ty.reference then
      some ⟨i+1, ((l.parameters.take i).flatMap (·.target.scalars)).length, ty.target.scalars.length⟩
    else none

def tail (l : Signature) : List Nat :=
  l.roots.flatMap fun r => (List.range r.width).map (r.base + ·)

def returnsRef (l : Signature) := l.result.reference

def resultTypes (l : Signature) :=
  if l.returnsRef then [ScalarType.index l.tail.length] else l.result.scalars

def outputs (l : Signature) :=
  l.resultTypes ++ (l.parameters.filter RustType.reference).flatMap (·.target.scalars)

def resultWidth (l : Signature) := l.resultTypes.length

end Signature
end Svr.Rust
