import Svr.Semantics.Rvalue
import Svr.Semantics.Place
import Svr.Semantics.Program

/-! A single physical heap is threaded through every activation. A saved
caller holds a continuation and addresses into that heap. Reference
registers are non-addressable values with allocation provenance. -/
namespace Svr.Semantics
open Svr.Rust Lean

inductive Origin where
  | input (holder : Nat)
  | borrowed (point : Point)
  | raw (src : Nat)
  deriving DecidableEq, ToExpr, Repr

/-- A binding identifies a view into a specific range of fields in this
activation. The same indices in another activation can denote other objects. -/
structure Binding where
  origin : Origin
  holder : Nat
  base : Nat
  width : Nat
  deriving DecidableEq, ToExpr, Repr

abbrev Refs := List Binding

structure Control where
  pc : Point
  refs : Refs
  storage : Storage
  deriving DecidableEq, ToExpr, Repr

def Body.entry (b : Body) : Control :=
  ⟨⟨0,0⟩, b.cfg.signature.bindings.reverse.map (fun r => ⟨.input r.holder, r.holder, r.base, r.width⟩),
    Storage.entry b.cfg⟩

def forget (refs : Refs) (base width : Nat) : Refs :=
  refs.filter fun r => r.base + r.width ≤ base || base + width ≤ r.base

theorem forget_disjoint {refs : Refs} {base width : Nat} {r : Binding}
    (remains : r ∈ forget refs base width) :
    r.base + r.width ≤ base ∨ base + width ≤ r.base := by
  simpa [forget] using (List.mem_filter.mp remains).2

/-- The ordinal counts declared fields. Their physical addresses are
already fixed by the frame using native byte offsets. -/
structure View where
  holder : Option Nat
  offset : Nat
  deriving DecidableEq, ToExpr, Repr

structure Located where
  view : View
  base : Nat
  type : RustType

def address (storage : Storage) (refs : Refs) (place : View) (width : Nat) : Except String Nat := do
  let some h := place.holder | return place.offset
  storage.require h true
  let some r := refs.find? (·.holder == h) | throw s!"no live loan for _{h}"
  if r.width < place.offset + width then throw "access outside borrowed place"
  return r.base + place.offset

theorem retired_register {m : Storage} {h : Nat} (retired : h ∈ m.vacant)
    (refs : Refs) (offset width : Nat) :
    address m refs ⟨some h, offset⟩ width = .error s!"unallocated pointer _{h}" := by
  simp [address, Storage.require, retired]
  rfl

def project (ty : RustType) (offset : Nat) (moving : Bool) : List Projection → Except String (Nat × RustType)
  | [] => .ok (offset,ty)
  | .deref :: _ => .error "unexpected dereference"
  | .field index :: rest => do
    if moving && ty.hasDestructor then throw "cannot partially move a record with a destructor"
    let some (i,_,field) := ty.field? index | throw "invalid field projection"
    project field (offset+i) moving rest

def resolve (b : Body) (storage : Storage) (refs : Refs) (place : Place)
    (moving : Bool := false) : Except String Located := do
  let id := place.local
  let some ty := b.cfg.declarations[id]? | throw s!"unknown local _{id}"
  let (holder,ty,field,projs) ← match ty,place.projection with
    | .pointer _ .exclusive target,.deref :: rest
    | .pointer _ .shared target,.deref :: rest => pure (some id,target,0,rest)
    | .pointer _ .raw _,_ => throw "raw access requires recovery"
    | .pointer ..,_ => throw "expected a dereferenced reference"
    | _,_ => do
      storage.require id false
      pure (none,ty,b.cfg.base id,place.projection)
  let (offset,t) ← project ty field moving projs
  unless t.observable || t.projectedRoot?.isSome do throw "place has no scalar value"
  let view := View.mk holder offset
  let base ← address storage refs view t.scalars.length
  unless (b.fields.drop base).take t.scalars.length == t.scalars do
    throw "invalid field sequence for place"
  return ⟨view,base,t⟩

def install (refs : Refs) (r : Binding) : Refs :=
  r :: refs.filter (·.holder != r.holder)

def relocate (storage : Storage) (refs : Refs) (src dst : Nat) (index : Option Nat) : Except String Refs := do
  storage.require dst true
  let some r := refs.find? (·.holder == src) | throw s!"no live loan for _{src}"
  let offset := index.getD 0
  let width := if index.isSome then 1 else r.width
  let base ← address storage refs ⟨some src, offset⟩ width
  let kept := if src == dst then refs else refs.filter (·.holder != dst)
  return kept.map fun b =>
    if b.holder == src then {b with holder := dst, base, width} else b

inductive Access where
  | read | move | write | lend | atomic
  deriving DecidableEq, ToExpr, Repr

inductive Event where
  | access (kind : Access) (place : View) (base width : Nat)
  | reserve (point : Point) (holder : Nat) (src : View) (base width : Nat) (shared : Bool)
  | seal (holder : Nat) (src : View) (base : Nat)
  | recover (src dst : Nat)
  | transfer (src dst : Nat) (index : Option Nat)
  deriving ToExpr

abbrev Events := List Event

structure Edge where
  target : Control
  events : Events := []
  deriving ToExpr

inductive Resume where
  | direct (edge : Edge)
  | pointer (dst : Nat) (choices : List (Int × Edge))
  deriving ToExpr

/-- Only a by-value result needs a physical store. Lent locations stay
in the caller's heap throughout the call. -/
structure Delivery where
  loans : List Nat
  dest : Nat
  result : List ScalarType
  resume : Resume
  /-- In the order of slice operands, independently of fixed reference loans. -/
  bases : List Nat := []
  deriving ToExpr

def select (key : Int) : List (Int × Edge) → Option Edge → Option Edge
  | [], other => other
  | (v, e) :: es, other => if key = v then some e else select key es other

/-- The mathematical observation is exported to the contract ABI.
A pointer result travels separately as the actual bytes of register 0. -/
structure Output where
  observation : Values
  pointer : Option Radium.Value := none
  deriving DecidableEq, Repr

/-- Slices use a base selected by the public ABI. A field access uses
the address transported in the pointer itself. Both denote typed bytes. -/
inductive CellPath where
  | slice (slot : Nat)
  | member (offset : Nat) (type : ScalarType)
  | buffer (base : Int) (type : ScalarType)
  | allocation (type : ScalarType)
  | array (type : ScalarType) (initialized : List Int)
  deriving DecidableEq, Repr, ToExpr

instance (i : Nat) : OfNat CellPath i := ⟨.slice i⟩

def CellPath.element (types : List ScalarType) : CellPath → Option ScalarType
  | .slice i => types[i]?
  | .member _ ty | .buffer _ ty => some ty
  | .allocation _ | .array .. => none

/-- A slice has an ABI slot and a struct field has a fixed offset.
A raw buffer carries its own dynamic physical base as an operand. -/
inductive CellOrigin where
  | fixed (path : CellPath)
  | buffer (base : Scalar) (type : ScalarType)
  deriving ToExpr

def CellOrigin.base : CellOrigin → Scalar
  | .fixed _ => .num 0
  | .buffer p _ => p

def CellOrigin.path (addr : Int) : CellOrigin → CellPath
  | .fixed p => p
  | .buffer _ t => .buffer addr t

def CellOrigin.element (types : List ScalarType) (o : CellOrigin) := (o.path 0).element types

structure Index where
  slot : CellOrigin
  element : ScalarType
  length : Scalar
  index : Scalar
  deriving ToExpr

def Index.path (src : Index) (s : Values) := src.slot.path (src.slot.base.eval s)

def elementAt (root : Field) (i : Int) : Field :=
  {root with loc := root.loc.offset root.type.layout.physical i}

def CellPath.project (xs : Fields) (key : Int) : CellPath → Option Field
  | .slice i => xs[i]?.map (elementAt · key)
  | .buffer addr ty => some (elementAt ⟨Radium.Handle.location addr,ty⟩ key)
  | .allocation _ | .array .. => none
  | .member off ty => some ⟨(Radium.Handle.location key).shift off,ty⟩

inductive Action where
  | ret (result : List Scalar)
  | fault
  | jump (edge : Edge)
  | clear (base width : Nat) (edge : Edge)
  | assign (base : Nat) (types : List ScalarType) (rhs : Rvalue) (edge : Edge)
  | rmw (op : Rmw) (base : Nat) (ty : ScalarType) (arg : Scalar) (dest : Nat) (edge : Edge)
  | allocArray (base : Nat) (element : ScalarType) (count : Scalar) (edge : Edge)
  | copyArray (element : ScalarType) (src dst count : Scalar) (edge : Edge)
  | freeArray (element : ScalarType) (pointer count : Scalar) (edge : Edge)
  | allocate (base : Nat) (payload : ScalarType) (value : Scalar) (edge : Edge)
  | release (nullable : Bool) (payload : ScalarType) (owner : Scalar) (edge : Edge)
  | formIndex (dest : Nat) (ty : ScalarType) (base index : Scalar) (edge : Edge)
  | loadIndex (base : Nat) (src : Index) (edge : Edge)
  | storeIndex (dst : Index) (value : Scalar) (edge : Edge)
  | guard (test : Scalar) (edge : Edge)
  | switch (test : Scalar) (cases : List (Int × Edge)) (other : Edge)
  | call (slot : Nat) (args : List Scalar) (delivery : Delivery)
  deriving ToExpr

structure Frame where
  span : Radium.StackSpan
  fields : Fields
  bases : Fields := []

abbrev Frame.first (f : Frame) := f.span.first

/-- References in this fragment can be moved and projected but their own
addresses cannot be taken. Registers hold pointer fragments, including the
original allocation identity. Field zero need not start at byte zero. -/
abbrev Registers := List (Nat × Radium.Value)

def readRegister (regs : Registers) (holder : Nat) : Option Radium.Value :=
  (regs.find? (fun p => p.1 == holder)).map Prod.snd

def output (sg : Svr.Rust.Signature) (regs : Registers) (r : Values) : Output :=
  ⟨r,if sg.returnsRef then readRegister regs 0 else none⟩

def Control.registers (c : Control) : Refs :=
  c.refs.filter fun r => !c.storage.vacant.contains r.holder

/-- A slice reborrow points to the input descriptor. The register protects
its metadata. Data accesses still require the corresponding indexed cell. -/
def Binding.pointee (r : Binding) (b : Body) : Option RustType := do
  let t ← b.cfg.declarations[r.holder]?
  if t.projectedRoot?.isSome then t.projectedRoot? else if t.element?.isSome then some t else t.pointee?

def Frame.pointer (f : Frame) (b : Body) (r : Binding) : Option Radium.Value := do
  let x ← f.fields[r.base]?
  let t ← r.pointee b
  let leaf ← t.leaves.head?
  let p := x.loc.shift (-(leaf.offset : Int))
  -- Only form a reference when one native object accounts for the view.
  guard ((f.fields.drop r.base).take t.leaves.length == locateFields p t)
  Radium.encodePtr p

def Frame.pointers (f : Frame) (b : Body) (c : Control) : Registers :=
  c.registers.map fun r => (r.holder,(f.pointer b r).getD [])

def Binding.deref (r : Binding) (b : Body) (v : Radium.Value) : Option Address := do
  let t ← r.pointee b
  guard (r.width == t.leaves.length)
  Address.ofPointer t v

def Event.uses (holder : Nat) : Event → Bool
  | .access _ p .. | .reserve _ _ p .. | .seal _ p .. => p.holder == some holder
  | .transfer src .. | .recover src _ => holder == src

/-- Materialize the addresses for this instruction. Only indirect operands
consult a register. The base index selects the operand's position in the
instruction, while the decoded pointer determines the physical location. -/
def Frame.addresses (f : Frame) (b : Body) (h : Radium.Heap) (es : Events) :
    Refs → Registers → Option Fields
  | [], [] => some f.fields
  | r :: rs, (id,v) :: vs => do
    guard (id == r.holder)
    let x ← r.deref b v
    guard (h.alive x.loc)
    let rest ← f.addresses b h es rs vs
    if es.any (Event.uses id) then
      return rest.take r.base ++ x.fields ++ rest.drop (r.base + r.width)
    return rest
  | _, _ => none

/-- Preserve the fragments of pointers that are still held or moved.
Only a new borrow needs to take the address of a source place. -/
def forward (b : Body) (r : Binding) (fresh : Radium.Value) : Refs → Registers → Radium.Value
  | old :: rest, (_,v) :: vs =>
    if old.origin == r.origin && old.base == r.base && old.pointee b == r.pointee b then v
    else forward b r fresh rest vs
  | _, _ => fresh

def Frame.carry (f : Frame) (b : Body) (old : Refs) (vs : Registers) (c : Control) : Registers :=
  c.registers.map fun r => (r.holder,forward b r ((f.pointer b r).getD []) old vs)

/-- A return transfers bytes into the destination register. The control
annotation of that continuation must describe the same physical address.
No scalar result or ordinal is consulted to resume a pointer call. -/
def receive (dst : Nat) (v : Radium.Value) (next : Control → Registers) (c : Control) :
    Registers :=
  (next c).map fun (i,w) => (i,if i == dst then v else w)

def matchPointer (dst : Nat) (v : Radium.Value) (next : Control → Registers) :
    List (Int × Edge) → Option Edge
  | [] => none
  | (_,e) :: rest =>
    if readRegister (next e.target) dst = some v then some e
    else matchPointer dst v next rest

def Resume.deliver (r : Output) (next : Control → Registers) :
    Resume → Option (Edge × (Control → Registers))
  | .direct e => if r.pointer.isNone then some (e,next) else none
  | .pointer dst choices => do
    let v ← r.pointer
    let e ← matchPointer dst v next choices
    return (e,receive dst v next)

structure Saved where
  caller : Image
  frame : Frame
  delivery : Delivery
  refs : Refs
  registers : Registers
  addresses : Fields

abbrev Stack := List Saved

inductive Config where
  | running (image : Image) (control : Control) (frame : Frame) (pointers : Registers) (stack : Stack)
  | returning (result : Output) (stack : Stack)

def running (i : Image) (c : Control) (f : Frame) (k : Stack) : Config :=
  .running i c f (f.pointers i.body c) k

structure Machine where
  config : Config
  heap : Radium.Heap

def enterFrame (b : Body) (h : Radium.Heap) (loans : Fields) (s : Values) :
    Option (Frame × Radium.Heap) := do
  let (locals,t) ← reserveObjects h b.cfg.objects
  let abi := b.cfg.signature
  let actual := abi.byValue.map s.get
  let mem ← storeFields t (locals.take abi.valueTypes.length) actual
  let count := abi.ownedTypes.length
  return (⟨⟨h.blocks.length,b.cfg.objects.length⟩,loans.take count ++ locals,loans.drop count⟩,mem)

def start (image : Image) (h : Radium.Heap) (loans : Fields) (s : Values) (k : Stack := []) :
    Option Machine := do
  let (f,mem) ← enterFrame image.body h loans s
  return ⟨running image image.body.entry f k,mem⟩

end Svr.Semantics
