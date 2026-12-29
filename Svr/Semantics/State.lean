import Svr.Semantics.Rvalue

/-! A single physical heap is threaded through every activation. A saved
caller holds a continuation and addresses into that heap. Reference
registers are non-addressable values with allocation provenance. -/
namespace Svr.Semantics
open Svr.Rust Lean

structure Body where
  cfg : CFG
  imports : List Svr.Rust.Signature
  deriving ToExpr

def Body.fields (b : Body) := b.cfg.fieldTypes
def Body.height (b : Body) := b.cfg.blocks.foldl (fun n block => n + block.statements.length + 1) 0

inductive Image where
  | link (identity : String) (code : Body) (imports : List Image)

def Image.body : Image → Body | .link _ b _ => b
def Image.id : Image → String | .link id _ _ => id
def Image.targets : Image → List Image | .link _ _ ts => ts

/- Peak stack space follows the deepest live callee. The body can call
several providers in sequence with the same available stack space. -/
mutual
  def Image.cost : Image → Nat
    | .link _ b targets => objectCost b.cfg.objects + importsCost targets

  def importsCost : List Image → Nat
    | [] => 0
    | i :: is => max i.cost (importsCost is)
end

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

def project (ty : RustType) (offset : Nat) : List Projection → Except String (Nat × RustType)
  | [] => .ok (offset,ty)
  | .deref :: _ => .error "unexpected dereference"
  | .field index :: rest => do
    let some (i,_,field) := ty.field? index | throw "invalid field projection"
    project field (offset+i) rest

def resolve (b : Body) (storage : Storage) (refs : Refs) (place : Place) : Except String Located := do
  let id := place.local
  let some ty := b.cfg.declarations[id]? | throw s!"unknown local _{id}"
  let (holder,ty,field,projs) ← match ty,place.projection with
    | .pointer _ false target,.deref :: rest => pure (some id,target,0,rest)
    | .pointer _ true _,_ => throw "raw access requires recovery"
    | .pointer ..,_ => throw "expected a dereferenced reference"
    | _,_ => do
      storage.require id false
      pure (none,ty,b.cfg.base id,place.projection)
  let (offset,t) ← project ty field projs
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
  | read | write | lend
  deriving DecidableEq, ToExpr, Repr

inductive Event where
  | access (kind : Access) (place : View) (base width : Nat)
  | reserve (point : Point) (holder : Nat) (src : View) (base width : Nat)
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
  | select (choices : List (Int × Edge))
  deriving ToExpr

/-- Only a by-value result needs a physical store. Lent locations stay
in the caller's heap throughout the call. -/
structure Delivery where
  loans : List Nat
  dest : Nat
  result : List ScalarType
  resume : Resume
  deriving ToExpr

def select (key : Int) : List (Int × Edge) → Option Edge → Option Edge
  | [], other => other
  | (v, e) :: es, other => if key = v then some e else select key es other

def Resume.choose (r : Values) : Resume → Option Edge
  | .direct e => some e
  | .select cases => Semantics.select (r 0) cases none

inductive Action where
  | ret (result : List Scalar)
  | fault
  | jump (edge : Edge)
  | clear (base width : Nat) (edge : Edge)
  | assign (base : Nat) (types : List ScalarType) (rhs : Rvalue) (edge : Edge)
  | guard (test : Scalar) (edge : Edge)
  | switch (test : Scalar) (cases : List (Int × Edge)) (other : Edge)
  | call (slot : Nat) (args : List Scalar) (delivery : Delivery)
  deriving ToExpr

structure Frame where
  first : Nat
  fields : Fields

/-- References in this fragment can be moved and projected but their own
addresses cannot be taken. Registers hold pointer fragments, including the
original allocation identity. Field zero need not start at byte zero. -/
abbrev Registers := List (Nat × Radium.Value)

def Control.registers (c : Control) : Refs :=
  c.refs.filter fun r => !c.storage.vacant.contains r.holder

def Binding.pointee (r : Binding) (b : Body) : Option RustType :=
  b.cfg.declarations[r.holder]?.bind RustType.pointee?

def Frame.pointer (f : Frame) (b : Body) (r : Binding) : Option Radium.Value := do
  let x ← f.fields[r.base]?
  let t ← r.pointee b
  let leaf ← t.leaves.head?
  Radium.encodePtr (x.loc.shift (-(leaf.offset : Int)))

def Frame.pointers (f : Frame) (b : Body) (c : Control) : Registers :=
  c.registers.map fun r => (r.holder,(f.pointer b r).getD [])

/-- Decode the actual fragments, apply the pointee layout and resolve all
its fields in declaration order. Losing provenance, mixing allocations or
changing a single offset invalidates the view even at equal scalar types. -/
def Binding.deref (r : Binding) (b : Body) (v : Radium.Value) : Option Fields := do
  let t ← r.pointee b
  let p ← Radium.decodePtr v
  let .alloc _ := p.provenance | none
  guard (0 < p.addr && p.aligned t.layout.physical && r.width == t.leaves.length)
  return locateFields p t

def Frame.checkPointers (f : Frame) (b : Body) : Refs → Registers → Bool
  | [], [] => true
  | r :: rs, (id,v) :: vs =>
    id == r.holder && r.deref b v == some ((f.fields.drop r.base).take r.width) &&
      f.checkPointers b rs vs
  | _, _ => false

structure Saved where
  caller : Image
  frame : Frame
  delivery : Delivery

abbrev Stack := List Saved

inductive Config where
  | running (image : Image) (control : Control) (frame : Frame) (pointers : Registers) (stack : Stack)
  | returning (result : Values) (stack : Stack)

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
  return (⟨h.blocks.length,loans ++ locals⟩,mem)

def start (image : Image) (h : Radium.Heap) (loans : Fields) (s : Values) (k : Stack := []) :
    Option Machine := do
  let (f,mem) ← enterFrame image.body h loans s
  return ⟨running image image.body.entry f k,mem⟩

end Svr.Semantics
