import Svr.Rust.CFG
import Svr.Semantics.Frame

/-! Physical places. A Rust address carries its pointee type. Field
projection uses byte offsets and dereference consumes pointer fragments
from a register or from a pointer-valued place in the same heap. -/
namespace Svr.Semantics
open Svr.Rust

structure Address where
  loc : Radium.Loc
  type : RustType
  deriving Repr

namespace Address

def region (x : Address) : Radium.Region := ⟨x.loc,x.type.layout.physical⟩

def fields (x : Address) : Fields := locateFields x.loc x.type

def field (x : Address) (i : Nat) : Option Address := do
  let (_,offset,ty) ← x.type.field? i
  return ⟨x.loc.shift offset,ty⟩

def ofPointer (t : RustType) (v : Radium.Value) : Option Address := do
  let p ← Radium.decodePtr v
  let .alloc _ := p.provenance | none
  guard (0 < p.addr && p.aligned t.layout.physical)
  return ⟨p,t⟩

def pointer (x : Address) := Radium.encodePtr x.loc

def deref (h : Radium.Heap) (x : Address) : Option Address := do
  let .pointer l _ target := x.type | none
  guard (l == ⟨8,8⟩)
  let y ← ofPointer target (← x.region.read h)
  guard (h.alive y.loc && h.inBounds y.loc y.type.layout.size)
  return y

def project (h : Radium.Heap) (x : Address) : List Projection → Option Address
  | [] => some x
  | .field i :: rest => do project h (← x.field i) rest
  | .deref :: rest => do project h (← x.deref h) rest

def storePointer (h : Radium.Heap) (x y : Address) : Option Radium.Heap := do
  let .pointer l kind target := x.type | none
  guard (l == ⟨8,8⟩ && target == y.type)
  unless kind == .raw do
    guard (0 < y.loc.addr && y.loc.aligned target.layout.physical &&
      h.alive y.loc && h.inBounds y.loc target.layout.size)
  x.region.write h (← y.pointer)

/-- Pointer arithmetic preserves provenance and checks the physical
allocation even when the resulting address is one past the object. -/
def offset (h : Radium.Heap) (x : Address) (count : Int) : Option Address := do
  guard (h.alive x.loc)
  return { x with loc := ← h.offset x.loc x.type.layout.physical count }

theorem decode {p : Radium.Loc} {t : RustType} {v : Radium.Value}
    (encoded : Radium.encodePtr p = some v) (id : Nat) (tag : p.provenance = .alloc id)
    (pos : 0 < p.addr) (aligned : p.aligned t.layout.physical) :
    ofPointer t v = some ⟨p,t⟩ := by
  simp [ofPointer, Radium.pointer_roundtrip encoded,tag,pos,aligned,guard]

theorem deref_origin {x y : Address} {h : Radium.Heap} (ok : x.deref h = some y) :
    ∃ v, x.region.read h = some v ∧ Radium.decodePtr v = some y.loc ∧
      h.alive y.loc ∧ h.inBounds y.loc y.type.layout.size := by
  unfold deref at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨z,p,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,live,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    refine ⟨v,read,?_,?_⟩
    · unfold ofPointer at p
      obtain ⟨q,dec,res⟩ := Option.bind_eq_some_iff.mp p
      split at res
      · obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp res
        cases found
        exact dec
      · contradiction
    · simpa [guard] using live
  · contradiction

end Address
end Svr.Semantics
