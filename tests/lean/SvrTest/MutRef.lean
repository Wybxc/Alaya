import Svr.Logic.MutRef.View

/-! A load must be justified by the current generation, a pending view
and readable bytes. Each premise is tested in the physical semantics. -/
namespace SvrTest.MutRef
open Svr.Semantics Svr.Semantics.Boundary Svr.Logic.Spatial

private def key : Allocation := ⟨11,3⟩
private def view : View := ⟨1, ⟨0,255⟩⟩
private def data := view.type.word.pack [41,22]
private def heap (generation : Nat) (bytes : Radium.Chunk) (pending : Option View) : Memory :=
  Noel.Ghost.Heap.Map.empty.set key.allocation (some ⟨generation, bytes, pending⟩)

-- Reading returns the second field and leaves the original loan intact.
example : let h := heap key.generation data (some view)
    lang.step (.read key view) h (.value (ofFields [22])) h [] :=
  Physical.read (data := data) rfl rfl

example : ¬lang.Reducible (.read key view) (heap 4 data (some view)) := by
  simp [read_iff, heap, key]

example : ¬lang.Reducible (.read key view) (heap 3 data none) := by
  simp [read_iff, heap]

example : ¬lang.Reducible (.read key view) (heap 3 data (some ⟨0,view.type⟩)) := by
  simp [read_iff, heap, view]

private theorem unreadable (c : Radium.Chunk)
    (bad : view.type.word.readAt c view.index = none) :
    ¬lang.Reducible (.read key view) (heap key.generation c (some view)) := by
  simp [read_iff, heap, bad]

example : ¬lang.Reducible (.read key view)
    (heap key.generation (data.set 1 ⟨.poison,.readers 0⟩) (some view)) :=
  unreadable _ rfl

example : ¬lang.Reducible (.read key view)
    (heap key.generation (data.set 1 ⟨.plain 22,.writer⟩) (some view)) :=
  unreadable _ rfl

run_meta Alaya.Language.audit [``SelectedField.read, ``SelectedField.modifyRelease, ``read_iff]

end SvrTest.MutRef
