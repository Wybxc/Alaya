import Svr.Logic.Program.Language
import Svr.Logic.Typing.Entry
import Svr.Logic.Borrow.Noel
import LifetimeLogic.Noel
import Noel.Ghost.Heap
import Noel.Vault.Invariant
import Noel.Program.Rules

/-! The ghost signature separates physical memory from the per-activation
permission graphs. Both roles are available while a call executes. -/
namespace Svr.Logic.Spatial
open Noel Noel.Ghost Svr.Semantics.Boundary LifetimeLogic
open scoped Noel.Logic

inductive HeapRole

class Model where
  signature : Ghost.Signature
  [heap : InG signature HeapRole (Heap.Resource Nat Owner)]
  [lifetimes : InG signature (Authority.Role Permissions) (Authority.Resource Permissions)]

attribute [reducible] Model.signature
attribute [instance_reducible] Model.heap Model.lifetimes
attribute [scoped instance] Model.heap Model.lifetimes

abbrev standardModel : Model := {
  signature := Signature.sum (bank HeapRole (Heap.Resource Nat Owner)) (Authority.single Permissions) }
def heapName : Ghost.Name HeapRole := ⟨0⟩

variable [m : Model]

abbrev resources := m.signature
abbrev SpatialProp := iProp resources

def world : Noel.World lang SpatialProp where
  state h := Heap.interp heapName h
  forkPost _ := Connectives.emp

abbrev own (key : Allocation) (a : Owner) : SpatialProp :=
  Heap.pointsTo heapName key.allocation 1 a

def pre (p : Port) : SpatialProp :=
  if p.retains then own p.key p.before else Connectives.emp

/-- The projection and all its siblings still reside at the addresses
passed into the call. The hidden heap includes retired private blocks. -/
def contents (key : Allocation) (fields : Svr.Semantics.Fields) (types : List Svr.Rust.ScalarType)
    (cells : List Int) (view : Option Nat) : SpatialProp :=
  someOf fun t : Svr.Semantics.Radium.Heap =>
    Connectives.pure (Svr.Logic.Memory.Ready t fields ∧ fields.map Svr.Semantics.Field.type = types ∧
      Svr.Semantics.loadFields t fields = some cells) ∗ₙ own key ⟨key.generation,fields,t,view⟩

def post (p : Port) (r : Values) : SpatialProp :=
  if p.retains then
    contents p.key p.owners.fields p.signature.ownedTypes
      (r.data.drop p.signature.resultWidth) (pending p.signature.returnsRef r)
  else Connectives.emp

def owns (a : Arena) (h : Svr.Semantics.Radium.Heap) (gs : Accounts) : SpatialProp :=
  own a.key (a.active h) ∗ₙ ownedAccounts resources gs

theorem exclusive (a b : Owner) (key key' : Allocation) (same : key.allocation = key'.allocation) :
    own key a ∗ₙ own key' b ⊢ₙ Connectives.pure False :=
  Complete.trans (Heap.distinct heapName _ _ _ _) (BI.pure_mono fun ne => ne same)

end Svr.Logic.Spatial
