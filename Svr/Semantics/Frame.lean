import Svr.Semantics.Representation
import Svr.Semantics.Radium.Region
import Svr.Semantics.Radium.Handle

/-! A frame records addresses, never scalar contents. Its declaration
order is convenient for enumeration, but the offsets and alignment used
by every load and store are the target's, including any padding. -/
namespace Svr.Rust.ScalarType
open Svr.Semantics

def encode (ty : ScalarType) (v : Int) : Radium.Value :=
  if ty.isAddress then Radium.pointerBytes (Radium.Handle.location v)
  else if ty.layout.size = 0 then [] else ty.word.encode v

def readBytes (ty : ScalarType) (v : Radium.Value) : Option Int :=
  if ty.isAddress then Radium.Handle.decode v
  else if ty.layout.size = 0 then (if v.isEmpty then some 0 else none)
  else Radium.decodeInt ty.word v

def decode (ty : ScalarType) (v : Radium.Value) : Option Int := do
  let z ← ty.readBytes v
  guard (ty.lo ≤ z ∧ z ≤ ty.hi)
  return z

end Svr.Rust.ScalarType

namespace Svr.Semantics
open Svr.Rust

structure Field where
  loc : Radium.Loc
  type : ScalarType
  deriving DecidableEq, Repr

namespace Field

def region (x : Field) : Radium.Region := ⟨x.loc, x.type.layout.physical⟩

def load (x : Field) (h : Radium.Heap) : Option Int := do
  x.type.decode (← x.region.read h)

def store (x : Field) (h : Radium.Heap) (v : Int) : Option Radium.Heap := do
  guard (x.type.lo ≤ v ∧ v ≤ x.type.hi)
  x.region.write h (x.type.encode v)

def clear (x : Field) (h : Radium.Heap) : Option Radium.Heap :=
  x.region.write h (List.replicate x.type.layout.size .poison)

end Field

/-- A set of views into the shared Radium heap. Passing a mutable
argument passes these addresses unchanged. -/
abbrev Fields := List Field

def locateFields (p : Radium.Loc) (ty : RustType) : Fields :=
  ty.leaves.map fun f => ⟨p.shift f.offset, f.type⟩

def loadFields (h : Radium.Heap) (xs : Fields) : Option (List Int) :=
  xs.mapM (·.load h)

def storeFields (h : Radium.Heap) : Fields → List Int → Option Radium.Heap
  | [], [] => some h
  | x :: xs, z :: zs => do storeFields (← x.store h z) xs zs
  | _, _ => none

def clearFields (h : Radium.Heap) : Fields → Option Radium.Heap
  | [] => some h
  | x :: xs => do clearFields (← x.clear h) xs

/-- Each by-value object has its own allocation, including explicit Rust
padding. References travel in registers and refer to existing objects. -/
def reserveObjects (h : Radium.Heap) : List RustType → Option (Fields × Radium.Heap)
  | [] => some ([],h)
  | ty :: rest => do
    let (p,t) ← h.reserve .stack ty.layout.physical
    let (tail,u) ← reserveObjects t rest
    return (locateFields p ty ++ tail, u)

def objectCost : List RustType → Nat
  | [] => 0
  | ty :: rest => Radium.Heap.LayoutCost ty.layout.physical + objectCost rest

def objectTypes (os : List RustType) := os.flatMap RustType.scalars

end Svr.Semantics
