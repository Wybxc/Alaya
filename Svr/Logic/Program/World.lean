import Svr.Logic.Program.Language
import Svr.Logic.Typing.Call
import Svr.Logic.Borrow.Noel
import LifetimeLogic.Noel
import Noel.Program.Rules

/-! The world interprets the physical heap once. Stack capacity, live
allocations, individual regions and lifetime accounts can be passed
through rules independently. -/
namespace Svr.Logic.Spatial
open Noel Noel.Ghost Svr.Semantics.Boundary LifetimeLogic Memory
open scoped Noel.Logic

class Model where
  signature : Ghost.Signature
  [heap : InG signature HeapRole Piece]
  [lifetimes : InG signature (Authority.Role Permissions) (Authority.Resource Permissions)]

attribute [reducible] Model.signature
attribute [instance_reducible] Model.heap Model.lifetimes
attribute [scoped instance] Model.heap Model.lifetimes

abbrev standardModel : Model := {
  signature := Signature.sum (bank HeapRole Piece) (Authority.single Permissions) }

variable [m : Model]
abbrev resources := m.signature
abbrev SpatialProp := iProp resources

def world : Noel.World lang SpatialProp where
  state h := interp resources h
  forkPost _ := Connectives.emp

def capacity (n : Nat) : Piece :=
  .stack (Room · n)

abbrev space (n : Nat) : SpatialProp := Memory.owns resources (capacity n)

/-- A sequential step temporarily fixes the current state. Every disjoint
asset admitted at the call boundary must survive each individual update. -/
def executing (h : Svr.Semantics.Radium.Heap) (F : Footprint) : Piece :=
  .single (.stack (· = h) F)

def owns (F : Footprint) (h : Svr.Semantics.Radium.Heap) (gs : Accounts) : SpatialProp :=
  Memory.owns resources (executing h F) ∗ₙ ownedAccounts resources gs

end Svr.Logic.Spatial
