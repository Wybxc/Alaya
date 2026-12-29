import Svr.Link.Provides
import Noel.Ghost.Heap
import Noel.Vault.Invariant
import Noel.Program.Rules

/-! The physical state is a finite heap of exclusive owner allocations.
An activation computes in its private slots and publishes exactly the ABI
writeback at the outer return. A returned view keeps the allocation locked
until release. A compiler region index is never a heap key. -/
namespace Svr.Logic.Spatial
open Noel Noel.Ghost LifetimeLogic.Region Svr.Rust
open scoped Noel.Logic

abbrev Region := LifetimeLogic.Region
abbrev Values := Svr.Semantics.Store

structure View where
  index : Nat
  type : Svr.Rust.Range

structure Owner where
  generation : Nat
  fields : List Int
  pending : Option View

abbrev Memory := Heap.Map Nat Owner

/-- A whole mutable-argument footprint is one physical resource. Internal
loans can split disjoint views. Clients cannot split the full heap fragment. -/
structure Port where
  key : Region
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

/-- The final value is observed by the release step, not by projection. -/
def readField (xs : List Int) (i : Nat) : Values :=
  fun n => if n = 0 then xs[i]?.getD 0 else xs[n-1]?.getD 0

inductive Expr where
  | active (port : Option Port) (c : Svr.Semantics.Config)
  | write (key : Region) (view : View) (z : Int)
  | release (key : Region) (view : View)
  | value (r : Values)

def toVal : Expr → Option Values
  | .value r => some r
  | _ => none

inductive Physical : Expr → Memory → Expr → Memory → List Expr → Prop where
  | compute {port c es d h} : Svr.Semantics.Step c es d →
      Physical (.active port c) h (.active port d) h []
  | pureExit {r h} :
      Physical (.active none (.returning r [])) h (.value r) h []
  | commit {p : Port} {r} {h : Memory} : h.lookup p.key.allocation = some p.before →
      Physical (.active (some p) (.returning r [])) h (.value r)
        (h.set p.key.allocation (some (p.after r))) []
  | write {key : Region} {v : View} {xs : List Int} {z} {h : Memory} :
      h.lookup key.allocation = some ⟨key.generation, xs, some v⟩ →
      v.index < xs.length → v.type.lo ≤ z → z ≤ v.type.hi →
      Physical (.write key v z) h (.value (fun _ => z))
        (h.set key.allocation (some ⟨key.generation,xs.set v.index z,some v⟩)) []
  | release {key : Region} {v : View} {xs : List Int} {h : Memory} :
      h.lookup key.allocation = some ⟨key.generation, xs, some v⟩ → v.index < xs.length →
      Physical (.release key v) h (.value (readField xs v.index))
        (h.set key.allocation (some ⟨key.generation,xs,none⟩)) []

def lang : Noel.Language where
  Expr := Expr
  Val := Values
  State := Memory
  ofVal := Expr.value
  toVal := toVal
  step := Physical
  to_of _ := rfl
  of_to := by intro e r h; cases e <;> simp_all [toVal]
  no_value_step := by intro _ _ _ _ _ h; cases h <;> rfl

def port (key : Region) (image : Svr.Semantics.Image) (input : Values) : Option Port :=
  let layout := image.body.cfg.layout
  if layout.roots.isEmpty then none else some ⟨key,layout,input⟩

def start (key : Region) (image : Svr.Semantics.Image) (input : Values) : Expr :=
  .active (port key image input) (Svr.Semantics.start image input)

inductive HeapRole

class Model where
  signature : Ghost.Signature
  [heap : InG signature HeapRole (Heap.Resource Nat Owner)]

attribute [reducible] Model.signature
attribute [instance_reducible] Model.heap
attribute [scoped instance] Model.heap

abbrev singleHeap : Model := { signature := bank HeapRole (Heap.Resource Nat Owner) }
def heapName : Ghost.Name HeapRole := ⟨0⟩

variable [m : Model]

abbrev resources := m.signature
abbrev SpatialProp := iProp resources

def world : Noel.World lang SpatialProp where
  state h := Heap.interp heapName h
  forkPost _ := Connectives.emp

abbrev own (key : Region) (a : Owner) : SpatialProp :=
  Heap.pointsTo heapName key.allocation 1 a

def pre : Option Port → SpatialProp
  | none => Connectives.emp
  | some p => own p.key p.before

def post (p : Option Port) (r : Values) : SpatialProp :=
  match p with
  | none => Connectives.emp
  | some p => own p.key (p.after r)

theorem exclusive (a b : Owner) (key key' : Region) (same : key.allocation = key'.allocation) :
    own key a ∗ₙ own key' b ⊢ₙ Connectives.pure False :=
  Complete.trans (Heap.distinct heapName _ _ _ _) (BI.pure_mono fun ne => ne same)

end Svr.Logic.Spatial
