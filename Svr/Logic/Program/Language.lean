import Svr.Semantics.Boundary
import Noel.Ghost.Heap.Map
import Noel.Program.Language

/-! Instantiate the executable boundary for Noel. This defines only the
transition system and its value laws. The interpretation comes later. -/
namespace Svr.Logic.Spatial
open Svr.Semantics.Boundary

abbrev Memory := Noel.Ghost.Heap.Map Nat Owner

abbrev backing : MemoryOps Memory := ⟨Noel.Ghost.Heap.Map.lookup, Noel.Ghost.Heap.Map.set⟩

def lang : Noel.Language where
  Expr := Expr
  Val := Values
  State := Memory
  ofVal := Expr.value
  toVal := toVal
  step := Physical backing
  to_of _ := rfl
  of_to := by intro e r h; cases e <;> simp_all [toVal]
  no_value_step := by intro _ _ _ _ _ h; cases h <;> rfl

end Svr.Logic.Spatial
