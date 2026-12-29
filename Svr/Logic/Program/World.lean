import Svr.Logic.Program.Language
import Noel.Ghost.Heap
import Noel.Vault.Invariant
import Noel.Program.Rules

/-! Interpret the outer heap as an authoritative map and each owned
allocation as an exclusive fragment in any compatible ghost signature. -/
namespace Svr.Logic.Spatial
open Noel Noel.Ghost Svr.Semantics.Boundary
open scoped Noel.Logic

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

abbrev own (key : Allocation) (a : Owner) : SpatialProp :=
  Heap.pointsTo heapName key.allocation 1 a

def pre : Option Port → SpatialProp
  | none => Connectives.emp
  | some p => own p.key p.before

def post (p : Option Port) (r : Values) : SpatialProp :=
  match p with
  | none => Connectives.emp
  | some p => own p.key (p.after r)

theorem exclusive (a b : Owner) (key key' : Allocation) (same : key.allocation = key'.allocation) :
    own key a ∗ₙ own key' b ⊢ₙ Connectives.pure False :=
  Complete.trans (Heap.distinct heapName _ _ _ _) (BI.pure_mono fun ne => ne same)

end Svr.Logic.Spatial
