import Svr.Semantics.Boundary
import Noel.Program.Language

/-! Instantiate the executable boundary for Noel. This defines only the
transition system and its value laws. The interpretation comes later. -/
namespace Svr.Logic.Spatial
open Svr.Semantics.Boundary

def lang : Noel.Language where
  Expr := Expr
  Val := Values
  State := Svr.Semantics.Radium.Heap
  ofVal := Expr.value
  toVal := toVal
  step := Physical
  to_of _ := rfl
  of_to := by intro e r h; cases e <;> simp_all [toVal]
  no_value_step := by intro _ _ _ _ _ h; cases h <;> rfl

instance sequencing : lang.HasSeq where
  seq := Expr.seq
  ctx k := {
    nonvalue := fun _ => rfl
    lift := fun h => Physical.move h
    reflect := by
      intro e s d t fs hn step
      cases step with
      | move h => exact ⟨_,rfl,h⟩
      | resume => contradiction
  }
  ret v k := {
    nonvalue := rfl
    progress := fun _ => Physical.resume
    unique := by
      intro s d t fs step
      cases step with
      | move h => cases h
      | resume => exact ⟨rfl,rfl,rfl⟩
  }

end Svr.Logic.Spatial
