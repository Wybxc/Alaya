import Svr.Semantics.Scalar
import Svr.Semantics.Storage
import Svr.Rust

/-! Runtime addresses are relative to the current activation. A call saves its
caller and lends the actual argument cells to a fresh activation. A return
copies back only the cells specified by the ABI, before resuming the caller.
No proof, permission table or logical predicate is part of this machine. -/
namespace Svr.Semantics
open Svr.Rust Lean

structure Body where
  cfg : CFG
  imports : List Layout
  deriving ToExpr

def Body.slots (b : Body) :=
  b.cfg.layout.inputs ++ b.cfg.layout.outputs ++ b.cfg.locals

/-- Local call slots are independent of the order of the containing bundle.
A linked image retains the compiler identity at every call target. -/
inductive Image where
  | link (identity : String) (code : Body) (imports : List Image)

def Image.body : Image → Body | .link _ b _ => b
def Image.id : Image → String | .link id _ _ => id
def Image.targets : Image → List Image | .link _ _ ts => ts

inductive Origin where
  | input (holder : Nat)
  | loan (id : Nat)
  | projection (src : Nat)
  deriving DecidableEq, ToExpr, Repr

/-- A reference stores an actual slice of the current activation. The origin
survives moves, recovery and narrowing across a call. -/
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
  ⟨⟨0,0⟩, b.cfg.layout.roots.reverse.map (fun r => ⟨.input r.holder, r.holder, r.base, r.width⟩),
    Storage.entry b.cfg⟩

/-- Retiring a scalar invalidates all references into the retired storage.
A retired pointer register keeps its provenance as inaccessible bits until
the next allocation. A reborrow can outlive that register. -/
def forget (refs : Refs) (place : Local) : Refs :=
  refs.filter fun r => match place with
    | .pointer h => r.holder != h
    | .slots .. => !place.overlaps r.base r.width

theorem forget_slots {refs : Refs} {base width : Nat} {r : Binding}
    (remains : r ∈ forget refs (.slots base width)) :
    (Local.slots base width).overlaps r.base r.width = false := by
  simpa [forget] using (List.mem_filter.mp remains).2

/-- The same addressing operation is used for RHS operands, LHS places,
reference construction and argument binding. -/
def address (storage : Storage) (refs : Refs) (place : Place) (width : Nat) : Except String Nat := do
  let some h := place.holder | return place.offset
  storage.register h
  let some r := refs.find? (·.holder == h) | throw s!"no live loan for _{h}"
  if r.width < place.offset + width then throw "access outside borrowed place"
  return r.base + place.offset

theorem retired_register {m : Storage} {h : Nat} (retired : Local.pointer h ∈ m.vacant)
    (refs : Refs) (offset width : Nat) :
    address m refs ⟨some h, offset⟩ width = .error s!"unallocated pointer _{h}" := by
  simp [address, Storage.register, retired]
  rfl

/-- Installing a pointer overwrites the previous contents of that register.
NLL expiry alone never clears or otherwise changes physical registers. -/
def install (refs : Refs) (r : Binding) : Refs :=
  r :: refs.filter (·.holder != r.holder)

def relocate (storage : Storage) (refs : Refs) (src dst : Nat) (index : Option Nat) : Except String Refs := do
  storage.register dst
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

/-- A trace describes actual place accesses and reference instructions.
The caller of the machine supplies any logical interpretation. -/
inductive Event where
  | access (kind : Access) (place : Place) (base width : Nat)
  | reserve (id holder : Nat) (src : Place) (base width : Nat)
  | seal (holder : Nat) (src : Place) (base : Nat)
  | recover (src dst : Nat)
  | transfer (src dst : Nat) (index : Option Nat)
  deriving ToExpr

abbrev Events := List Event

structure Edge where
  target : Control
  events : Events := []
  deriving ToExpr

/-- An ABI write reads a slice of the returned store. All slices read
the same source, even in a call that overwrites an input. -/
structure Copy where
  src : Nat
  dst : Nat
  width : Nat
  deriving ToExpr

def publish (out : Store) (s : Store) : List Copy → Store
  | [] => s
  | c :: cs => publish out (update s c.dst c.width fun i => out (c.src + i)) cs

inductive Resume where
  | direct (edge : Edge)
  | select (choices : List (Int × Edge))
  deriving ToExpr

structure Delivery where
  writes : List Copy
  resume : Resume
  deriving ToExpr

def select (key : Int) : List (Int × Edge) → Option Edge → Option Edge
  | [], other => other
  | (v, e) :: es, other => if key = v then some e else select key es other

def Resume.choose (r : Store) : Resume → Option Edge
  | .direct e => some e
  | .select cases => Semantics.select (r 0) cases none

/-- Decoding one instruction resolves locations but never consults the
contents of memory. Branches carry program points, never subprograms. -/
inductive Action where
  | ret (result : List Scalar) (types : List Range)
  | fault
  | jump (edge : Edge)
  | marker (site : Nat) (edge : Edge)
  | assign (base : Nat) (types : List Range) (xs : List Scalar) (edge : Edge)
  | guard (test : Scalar) (edge : Edge)
  | switch (test : Scalar) (cases : List (Int × Edge)) (other : Edge)
  | call (slot : Nat) (args : List Scalar) (delivery : Delivery)
  deriving ToExpr

structure Saved where
  caller : Image
  locals : Store
  delivery : Delivery

abbrev Stack := List Saved

inductive Config where
  | running (image : Image) (control : Control) (locals : Store) (stack : Stack)
  | returning (result : Store) (stack : Stack)

def start (image : Image) (s : Store) (stack : Stack := []) : Config :=
  .running image image.body.entry s stack

end Svr.Semantics
