import Svr.Semantics.Run

/-! Physical operations at the outer call boundary. Private execution
uses the CFG machine. A completed call publishes the owner fields and a
returned view selects one of them until release. The concrete finite map
and its separation logic interpretation are supplied independently. -/
namespace Svr.Semantics.Boundary
open Svr.Rust

/-- A physical allocation key distinguishes reuse of the same address.
It is chosen by the environment independently of the compiler's regions. -/
structure Allocation where
  allocation : Nat
  generation : Nat
  deriving DecidableEq, Repr

abbrev Values := Svr.Semantics.Store

structure View where
  index : Nat
  type : Svr.Rust.Range

structure Owner where
  generation : Nat
  fields : List Int
  pending : Option View

structure MemoryOps (M : Type) where
  lookup : M → Nat → Option Owner
  set : M → Nat → Option Owner → M

/-- The ABI publishes all mutable arguments as one allocation. -/
structure Port where
  key : Allocation
  layout : Layout
  input : Values

def Port.before (p : Port) : Owner :=
  ⟨p.key.generation, p.layout.tail.map p.input, none⟩

def Port.after (p : Port) (r : Values) : Owner :=
  let count := p.layout.resultWidth
  let owner := (List.range p.layout.tail.length).map fun j => r (count+j)
  let pending := if p.layout.returnsRef then
    let index := (r 0).toNat
    p.layout.outputs[count+index]?.map (fun range => View.mk index range)
  else none
  ⟨p.key.generation, owner, pending⟩

/-- Release observes the field contents after the last write. -/
def readField (xs : List Int) (i : Nat) : Values :=
  fun n => if n = 0 then xs[i]?.getD 0 else xs[n-1]?.getD 0

inductive Expr where
  | active (port : Option Port) (c : Svr.Semantics.Config)
  | write (key : Allocation) (view : View) (z : Int)
  | release (key : Allocation) (view : View)
  | value (r : Values)

def toVal : Expr → Option Values
  | .value r => some r
  | _ => none

inductive Physical {M : Type} (mem : MemoryOps M) : Expr → M → Expr → M → List Expr → Prop where
  | compute {port c es d h} : Svr.Semantics.Step c es d →
      Physical mem (.active port c) h (.active port d) h []
  | pureExit {r h} :
      Physical mem (.active none (.returning r [])) h (.value r) h []
  | commit {p : Port} {r} {h : M} : mem.lookup h p.key.allocation = some p.before →
      Physical mem (.active (some p) (.returning r [])) h (.value r)
        (mem.set h p.key.allocation (some (p.after r))) []
  | write {key : Allocation} {v : View} {xs : List Int} {z} {h : M} :
      mem.lookup h key.allocation = some ⟨key.generation, xs, some v⟩ →
      v.index < xs.length → v.type.lo ≤ z → z ≤ v.type.hi →
      Physical mem (.write key v z) h (.value (fun _ => z))
        (mem.set h key.allocation (some ⟨key.generation,xs.set v.index z,some v⟩)) []
  | release {key : Allocation} {v : View} {xs : List Int} {h : M} :
      mem.lookup h key.allocation = some ⟨key.generation, xs, some v⟩ → v.index < xs.length →
      Physical mem (.release key v) h (.value (readField xs v.index))
        (mem.set h key.allocation (some ⟨key.generation,xs,none⟩)) []

def port (key : Allocation) (image : Svr.Semantics.Image) (input : Values) : Option Port :=
  let layout := image.body.cfg.layout
  if layout.roots.isEmpty then none else some ⟨key,layout,input⟩

def start (key : Allocation) (image : Svr.Semantics.Image) (input : Values) : Expr :=
  .active (port key image input) (Svr.Semantics.start image input)

end Svr.Semantics.Boundary
