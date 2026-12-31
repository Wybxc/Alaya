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
  /-- Box or its null niche. The physical value retains provenance. -/
  | address (nullable : Bool)
  | rawAddress
  deriving DecidableEq, Repr, ToExpr

structure ScalarType where
  layout : Layout
  signed : Bool
  validity : Validity
  deriving DecidableEq, Repr, ToExpr

/-- A reference is returned as a field index only in the external value ABI. -/
def ScalarType.index (length : Nat) : ScalarType := ⟨⟨8,8⟩,false,.tag length⟩

def ScalarType.rawAddress : ScalarType := ⟨⟨8,8⟩,false,.rawAddress⟩

def ScalarType.address (nullable : Bool) : ScalarType := ⟨⟨8,8⟩,false,.address nullable⟩

def ScalarType.isAddress (t : ScalarType) : Bool :=
  match t.validity with
  | .address _ | .rawAddress => true
  | _ => false

def ScalarType.isOwner (t : ScalarType) : Bool :=
  match t.validity with
  | .address _ => true
  | _ => false

/-- The pointer kind is part of the ABI and of type equality. A raw
pointer requires recovery even when its pointee is identical. -/
inductive PointerKind where
  | exclusive | shared | raw
  deriving DecidableEq, Repr, ToExpr

inductive RustType where
  | int (layout : Layout) (kind : Integer)
  /-- An integer with interior mutability. Only shared reference
  parameters can introduce these cells. -/
  | atomic (layout : Layout) (kind : Integer)
  | bool (layout : Layout)
  | never (layout : Layout)
  /-- An operation is represented by its typed slot in the image. Its code
  address has no scalar observation and cannot be inspected or returned. -/
  | operation (layout : Layout)
  /-- The fixed frame holds the length. The separate base table retains
  the actual data address across shared and exclusive reborrows. -/
  | slice (layout element : Layout) (kind : Integer) (shared : Bool := false)
  /-- A thin data address carries no loan register or implicit permission.
  The pointed-to bytes have to be supplied by a spatial assertion. -/
  | dataPtr (layout : Layout) (writable : Bool) (element : ScalarType)
  /-- The nominal pointee is finite even when its definition is recursive.
  Operations on its fields retain their own layouts and byte offsets. -/
  | boxed (layout : Layout) (pointee : String) (nullable : Bool) (payload : Option ScalarType)
  /-- A field at offset zero behind an optional thin box. Its access
  capability covers the whole owner. The option also stores the actual
  pointer (or the null niche) in the frame. -/
  | elementLoan (layout : Layout) (root : RustType) (element : ScalarType) (optional : Bool)
  | projected (layout : Layout) (owner element : String) (optional : Bool)
  | enumeration (layout : Layout) (path : String) (variants : Nat) (signed : Bool)
  | product (layout : Layout) (path : Option String) (fields : List (Nat × RustType))
      (destructor : Bool := false)
  | pointer (layout : Layout) (kind : PointerKind) (pointee : RustType)
  deriving Repr, ToExpr

namespace RustType

/- The derived equality for a nested inductive is opaque to reduction
in the kernel. Structural recursion keeps type checks in fetch computable. -/
mutual
  def same : RustType → RustType → Bool
    | .int a i, .int b j | .atomic a i, .atomic b j => a == b && i == j
    | .bool a, .bool b | .never a, .never b | .operation a, .operation b => a == b
    | .slice a x i s, .slice b y j t => a == b && x == y && i == j && s == t
    | .dataPtr a x t, .dataPtr b y u => a == b && x == y && t == u
    | .boxed a p x u, .boxed b q y v => a == b && p == q && x == y && u == v
    | .elementLoan a r x u, .elementLoan b s y v => a == b && same r s && x == y && u == v
    | .projected a p x u, .projected b q y v => a == b && p == q && x == y && u == v
    | .enumeration a p n s, .enumeration b q m t => a == b && p == q && n == m && s == t
    | .pointer a r x, .pointer b s y => a == b && r == s && same x y
    | .product a p xs d, .product b q ys e => a == b && p == q && sameFields xs ys && d == e
    | _, _ => false

  def sameFields : List (Nat × RustType) → List (Nat × RustType) → Bool
    | [], [] => true
    | (i,x) :: xs, (j,y) :: ys => i == j && same x y && sameFields xs ys
    | _, _ => false
end

instance : BEq RustType := ⟨same⟩

mutual
  theorem same_iff (x y : RustType) : same x y = true ↔ x = y := by
    cases x <;> cases y <;> simp [same,and_assoc]
    · rw [same_iff]; simp
    · rw [sameFields_iff]; simp
    · rw [same_iff]; simp

  theorem sameFields_iff (xs ys : List (Nat × RustType)) :
      sameFields xs ys = true ↔ xs = ys := by
    cases xs with
    | nil => cases ys <;> simp [sameFields]
    | cons x xs =>
      cases x
      cases ys with
      | nil => simp [sameFields]
      | cons y ys =>
        cases y
        simp only [sameFields,Bool.and_eq_true,beq_iff_eq,List.cons.injEq,Prod.mk.injEq]
        rw [same_iff,sameFields_iff]
end

instance : LawfulBEq RustType where
  eq_of_beq := (same_iff _ _).mp
  rfl := (same_iff _ _).mpr rfl

def layout : RustType → Layout
  | .int l _ | .atomic l _ | .bool l | .never l | .operation l | .slice l .. | .dataPtr l .. | .elementLoan l .. | .boxed l .. | .projected l .. | .enumeration l .. | .product l .. | .pointer l .. => l

def projectedRoot? : RustType → Option RustType
  | .elementLoan _ root .. => some root
  | .projected _ owner .. => some (.boxed ⟨8,8⟩ owner true none)
  | _ => none

def optionalLoan : RustType → Bool
  | .projected _ _ _ true | .elementLoan _ _ _ true => true
  | _ => false

def pointee? : RustType → Option RustType
  | t@(.projected _ _ _ false) => t.projectedRoot?
  | .pointer _ _ t => some t
  | _ => none

def target (t : RustType) := t.pointee?.getD t

def reference : RustType → Bool
  | .pointer _ .exclusive _ | .pointer _ .shared _ => true
  | _ => false

def sharedRef : RustType → Bool
  | .pointer _ .shared _ | .slice _ _ _ true => true
  | _ => false

def isAtomic : RustType → Bool
  | .atomic .. => true
  | _ => false

def scalar? : RustType → Option ScalarType
  | .int l kind | .atomic l kind => some ⟨l,kind.signed,.integer⟩
  | .bool l => some ⟨l,false,.boolean⟩
  | .elementLoan _ _ _ opt => some (.address opt)
  | .projected _ _ _ true => some (.address true)
  | .dataPtr l .. => some ⟨l,false,.rawAddress⟩
  | .boxed l _ nullable _ => some ⟨l,false,.address nullable⟩
  | .enumeration l _ n s => some ⟨l,s,.tag n⟩
  | _ => none

structure Leaf where
  offset : Nat
  type : ScalarType
  deriving DecidableEq, Repr, ToExpr

mutual
  def leaves : RustType → List Leaf
    | .slice .. => [⟨8,⟨⟨8,8⟩,false,.integer⟩⟩]
    | .product _ _ fields _ => leavesOf fields
    | t => (t.scalar?.map (Leaf.mk 0)).toList

  def leavesOf : List (Nat × RustType) → List Leaf
    | [] => []
    | (offset,f) :: fs =>
      (leaves f).map (fun leaf => {leaf with offset := offset + leaf.offset}) ++ leavesOf fs
end

def scalars (t : RustType) : List ScalarType := t.leaves.map Leaf.type

mutual
  /-- Declaration-order indices of subobjects with the requested Rust type.
  These indices describe public observations. Physical access uses the
  compiler's byte offsets, and equal layouts alone do not identify types. -/
  def projections (wanted : RustType) : RustType → List Nat
    | .product l name fs d =>
      if wanted == .product l name fs d then [0] else projectionsOf wanted fs
    | t => if wanted == t then [0] else []

  def projectionsOf (wanted : RustType) : List (Nat × RustType) → List Nat
    | [] => []
    | (_,f) :: fs =>
      projections wanted f ++ (projectionsOf wanted fs).map (f.leaves.length + ·)
end

/- One entry per ABI scalar. A by-value scalar box also transfers a
ticket and the initialized pointee at its current pointer observation. -/
mutual
  def payloads : RustType → List (Option (Bool × ScalarType))
    | .boxed _ _ nullable v => [v.map (nullable,·)]
    | .product _ _ fs _ => fieldPayloads fs
    | t => List.replicate t.scalars.length none

  def fieldPayloads : List (Nat × RustType) → List (Option (Bool × ScalarType))
    | [] => []
    | (_,ty) :: rest => ty.payloads ++ fieldPayloads rest
end

def ownsHeap (ty : RustType) : Bool := ty.target.payloads.any Option.isSome

def field? (t : RustType) (index : Nat) : Option (Nat × Nat × RustType) := do
  let .product _ _ fields _ := t | none
  let (offset,field) ← fields[index]?
  let ordinal := ((fields.take index).map (fun (_, f) => f.leaves.length)).sum
  return (ordinal,offset,field)

private def fitsField (parent : Layout) (field : Nat × RustType) : Bool :=
  let child := field.2.layout
  field.1 + child.size ≤ parent.size && child.align ≤ parent.align && field.1 % child.align == 0

/-- A user destructor runs on the whole record, including its fields. -/
def hasDestructor : RustType → Bool
  | .product _ _ _ d => d
  | _ => false

mutual
  /-- Flatten only records without a user destructor. The fields of a
  `Drop` record share one initialization flag, while siblings can move
  independently. Positions here are ABI slots, not byte offsets. -/
  def dropSlots : RustType → List Nat
    | .product _ _ fs true => List.range (leavesOf fs).length
    | .product _ _ fs false => dropSlotsOf fs
    | _ => []

  def dropSlotsOf : List (Nat × RustType) → List Nat
    | [] => []
    | (_,t) :: fs => dropSlots t ++ (dropSlotsOf fs).map (t.leaves.length + ·)
end

def containsDestructor (t : RustType) : Bool := !t.dropSlots.isEmpty

private def apart (a b : Nat × RustType) : Bool :=
  a.2.layout.size == 0 || b.2.layout.size == 0 ||
    a.1 + a.2.layout.size ≤ b.1 || b.1 + b.2.layout.size ≤ a.1

mutual
  def valid : RustType → Bool
    | .int l k => l.valid && l.size == k.bytes
    | .atomic l k => l.valid && l.size == k.bytes && l.align == l.size && l.size ≤ 8
    | .bool l => l.valid && l.size == 1
    | .operation l => l == ⟨8,8⟩
    | .slice l el k _ => l == ⟨16,8⟩ && el.valid && el.size == k.bytes
    | .elementLoan l root el _ => l == ⟨8,8⟩ && valid root && !root.scalars.isEmpty &&
        el.layout.valid && el.layout.size > 0 && !el.isAddress
    | .projected l owner el _ => l == ⟨8,8⟩ && !owner.isEmpty && !el.isEmpty
    | .dataPtr l _ t => l == ⟨8,8⟩ && t.layout.valid && t.layout.size > 0 && !t.isAddress
    | .boxed l name _ payload => l == ⟨8,8⟩ && !name.isEmpty &&
      payload.all (fun ty => ty.layout.valid && ty.layout.size > 0 && !ty.isAddress)
    | .never l => l.valid && l.size == 0
    | .enumeration l name n _ => l.valid && !name.isEmpty && 0 < n &&
        ((n == 1 && l.size == 0) || [1,2,4,8,16].contains l.size)
    | .product l name fs d =>
      l.valid && name.all (!·.isEmpty) && validFields l fs &&
      (!d || (name.isSome && !(leavesOf fs).isEmpty))
    | .pointer l k target => l == ⟨8,8⟩ && valid target && (!target.isAtomic || k == .shared)

  def validFields (l : Layout) : List (Nat × RustType) → Bool
    | [] => true
    | (off,t) :: fs =>
      fitsField l (off,t) && valid t && !t.isAtomic &&
      fs.all (apart (off,t)) && validFields l fs
end

mutual
  /-- The finite mathematical ABI currently describes products of scalar
  observations. Physical addresses can also hold pointer-valued fields. -/
  def observable : RustType → Bool
    | .product _ _ fs _ => observableFields fs
    | .projected .. | .elementLoan .. | .pointer .. | .never .. | .operation .. | .slice .. => false
    | _ => true

  def observableFields : List (Nat × RustType) → Bool
    | [] => true
    | (_,t) :: fs => observable t && observableFields fs
end

def localType : RustType → Bool
  | .atomic .. => false
  | .projected .. | .elementLoan .. => true
  | .operation _ | .slice .. => true
  | .never _ => true
  | .pointer _ _ t => t.observable
  | t => t.observable

def element? : RustType → Option ScalarType
  | .slice _ el k _ => some ⟨el,k.signed,.integer⟩
  | _ => none

/-- A reborrow may forget write access while retaining the exact element
type. The holder type controls all uses through the reborrow. -/
def lendsSlice : RustType → RustType → Bool
  | .slice l el k shared, .slice l' el' k' readOnly =>
    l == l' && el == el' && k == k' && (!shared || readOnly)
  | _, _ => false

def parameter : RustType → Bool
  | .atomic .. => false
  | .operation _ | .slice .. => true
  | .pointer _ .exclusive t | .pointer _ .shared t => t.observable
  | t => t.observable

end RustType

structure Root where
  holder : Nat
  base : Nat
  width : Nat
  deriving DecidableEq, ToExpr, Repr

structure Signature where
  parameters : List RustType
  result : RustType
  /-- The one-bit exit tag precedes both the Rust return payload and
  the final borrowed fields. Only a normal exit initializes the caller's
  destination. Unwinding uses zero padding in the observation. -/
  mayUnwind : Bool := false
  deriving BEq, ToExpr, Repr

namespace Signature

/-- On an exceptional exit the result slots are zero-filled. Only plain
scalar fields may occupy these slots. Zero cannot stand for a loan, an
allocation ticket, or a value with a pending destructor. -/
def unwindResult (l : Signature) : Bool :=
  l.result.observable && !l.result.isAtomic && !l.result.containsDestructor &&
    l.result.scalars.all fun t => t.validity == .integer || t.validity == .boolean

def observable (l : Signature) : Bool :=
  (!l.mayUnwind || l.unwindResult) &&
  l.parameters.all RustType.parameter && (match l.result with
    | .never _ => true
    | t@(.projected _ _ _ true) | t@(.elementLoan _ _ _ true) =>
      match l.parameters.filter RustType.reference with
      | [.pointer _ .exclusive root] => t.projectedRoot? == some root
      | _ => false
    | .operation _ | .slice .. | .pointer _ .shared _ => false
    | t => t.parameter)

def slices (l : Signature) := l.parameters.filterMap RustType.element?

def inputs (l : Signature) := l.parameters.flatMap (·.target.scalars)

def roots (l : Signature) : List Root :=
  l.parameters.zipIdx.filterMap fun (ty,i) =>
    if ty.reference then
      some ⟨i+1, ((l.parameters.take i).flatMap (·.target.scalars)).length, ty.target.scalars.length⟩
    else none

def tail (l : Signature) : List Nat :=
  l.roots.flatMap fun r => (List.range r.width).map (r.base + ·)

/-- Pairs of public input slots and indices in the returned loan tail that must
be returned unchanged. Shared atomics have a separate update rule. -/
def frozen (l : Signature) : List (Nat × Nat) :=
  let readonly := l.roots.filter fun r =>
    l.parameters[r.holder-1]?.any fun t => t.sharedRef && !t.target.isAtomic
  let keys := readonly.flatMap fun r => (List.range r.width).map (r.base + ·)
  l.tail.zipIdx.filter fun (i,_) => keys.contains i

def returnsRef (l : Signature) := l.result.reference

def projections (l : Signature) : List Nat :=
  match l.parameters.filter RustType.reference with
  | [root] => RustType.projections l.result.target root.target
  | _ => []

def resultChoices (l : Signature) : Option (List Int) :=
  if l.returnsRef then some (l.projections.map Int.ofNat) else
  -- A diverging callee cannot furnish an observation on a normal return.
  match l.result with
  | .never _ => some []
  | _ => none

def resultTypes (l : Signature) :=
  if l.returnsRef then [ScalarType.index l.tail.length] else
  if l.mayUnwind then ⟨⟨1,1⟩,false,.boolean⟩ :: l.result.scalars else l.result.scalars

def outputs (l : Signature) :=
  l.resultTypes ++ (l.parameters.filter RustType.reference).flatMap (·.target.scalars)

private def payloadSlots (ts : List (Option (Bool × ScalarType))) :=
  ts.zipIdx.filterMap fun (t,i) => t.map (i,·)

def heapInputs (l : Signature) :=
  payloadSlots (l.parameters.flatMap (·.target.payloads))

def heapOutputs (l : Signature) :=
  let result := if l.returnsRef then [none] else l.result.payloads
  let tag := if l.mayUnwind then [none] else []
  payloadSlots (tag ++ result ++ (l.parameters.filter RustType.reference).flatMap (·.target.payloads))

def transfersHeap (l : Signature) : Bool :=
  !l.heapInputs.isEmpty || !l.heapOutputs.isEmpty

def resultWidth (l : Signature) := l.resultTypes.length

end Signature
end Svr.Rust
