import Svr.Logic.MutRef.View

/-! A load requires the current generation, the pending field,
valid allocation provenance and readable bytes. -/
namespace SvrTest.MutRef
open Svr.Semantics Svr.Semantics.Boundary Svr.Logic.Spatial

private def key : Allocation := ⟨11,3⟩
private def ty : Svr.Rust.ScalarType := ⟨⟨1,1⟩,false,.integer⟩
private def fields : Fields := [⟨⟨.alloc 0,16⟩,ty⟩,⟨⟨.alloc 0,17⟩,ty⟩]
private def data := ty.word.pack [41,22]
private def physical (bytes : Radium.Chunk) : Radium.Heap :=
  ⟨[⟨16,bytes.length,.stack,some bytes⟩]⟩
private def heap (generation : Nat) (bytes : Radium.Chunk) (pending : Option Nat) : Env :=
  Noel.Ghost.Heap.Map.empty.set key.allocation (some ⟨generation,fields,physical bytes,pending⟩)

example : let h := heap key.generation data (some 1)
    lang.step (.read key 1) h (.value (ofFields [22])) h [] :=
  Physical.read (fields := fields) (h := physical data) rfl rfl

example : ¬lang.Reducible (.read key 1) (heap 4 data (some 1)) := by
  simp [read_iff,heap,key]

example : ¬lang.Reducible (.read key 1) (heap 3 data none) := by
  simp [read_iff,heap]

example : ¬lang.Reducible (.read key 1) (heap 3 data (some 0)) := by
  simp [read_iff,heap]

private theorem unreadable (c : Radium.Chunk) (bad : Fields.load (physical c) fields 1 = none) :
    ¬lang.Reducible (.read key 1) (heap key.generation c (some 1)) := by
  simp [read_iff,heap,bad]

example : ¬lang.Reducible (.read key 1)
    (heap key.generation (data.set 1 ⟨.poison,.readers 0⟩) (some 1)) :=
  unreadable _ rfl

example : ¬lang.Reducible (.read key 1)
    (heap key.generation (data.set 1 ⟨.plain 22,.writer⟩) (some 1)) :=
  unreadable _ rfl

example : ¬lang.Reducible (.release key 1) (heap key.generation data none) :=
  no_double_release (fs := fields) (h := physical data) rfl

example : ¬lang.Reducible (.write key 1 88) (heap 4 data (some 1)) :=
  stale_write (a := ⟨4,fields,physical data,some 1⟩) rfl (by decide)

example : Fields.load ((physical data).close 0) fields 1 = none := rfl
example : Fields.load (physical data) [⟨⟨.alloc 1,17⟩,ty⟩] 0 = none := rfl

run_meta Alaya.Language.audit [``SelectedField.read, ``SelectedField.modifyRelease, ``read_iff]

end SvrTest.MutRef
