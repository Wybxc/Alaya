import Svr.Logic.Program.Interleaving
import Alaya.Language.Audit

/-! A writer may run before, between or after the two reads. The reader
must account for interference at every instruction, including resume. -/
namespace SvrTest.Interleaving
open Svr.Semantics Svr.Semantics.Boundary Svr.Logic.Spatial Svr.Logic.Memory
open Svr.Spec (Correctness)

private def reader (x : Field) := Expr.seq (.read x) (fun _ => .read x)

private def reading (x : Field) (a : Parallel.Thread) : Prop :=
  a = ⟨reader x,3⟩ ∨
  (∃ z, a = ⟨.seq (.value z) (fun _ => .read x),2⟩) ∨
  a = ⟨.read x,1⟩ ∨ ∃ z, a = ⟨.value z,0⟩

private def writing (x : Field) (b : Parallel.Thread) : Prop :=
  b = ⟨.write x 2,1⟩ ∨ ∃ z, b = ⟨.value z,0⟩

private def holds (x : Field) : Parallel.Invariant where
  holds a b h := reading x a ∧ writing x b ∧ Available h x ∧ ∃ z,
    x.load h = some z ∧ (z = 0 ∨ z = 2)

private def eitherValue (r : Svr.Semantics.Output) :=
  r.observation 0 = 0 ∨ r.observation 0 = 2

private theorem reads (mode : Correctness) (x : Field) :
    (holds x).Preserved mode eitherValue := by
  rintro a b h ⟨phase,writer,live,z,load,good⟩ nv
  have read := Physical.read load
  rcases phase with rfl | ⟨v,rfl⟩ | rfl | ⟨v,rfl⟩
  · have next := Physical.move (k := fun _ => .read x) read
    refine ⟨⟨_,_,_,next⟩,?_⟩
    intro d t fs actual
    obtain ⟨rfl,rfl,rfl⟩ := next.unique actual
    exact ⟨rfl,2,fun _ => Nat.lt_succ_self _,⟨.inr (.inl ⟨_,rfl⟩),writer,live,z,load,good⟩,by simp [toVal]⟩
  · have next := Physical.resume (k := fun _ => .read x) (r := v) (h := h)
    refine ⟨⟨_,_,_,next⟩,?_⟩
    intro d t fs actual
    obtain ⟨rfl,rfl,rfl⟩ := next.unique actual
    exact ⟨rfl,1,fun _ => Nat.lt_succ_self _,⟨.inr (.inr (.inl rfl)),writer,live,z,load,good⟩,by simp [toVal]⟩
  · refine ⟨⟨_,_,_,read⟩,?_⟩
    intro d t fs actual
    obtain ⟨rfl,rfl,rfl⟩ := read.unique actual
    refine ⟨rfl,0,fun _ => Nat.lt_succ_self _,⟨.inr (.inr (.inr ⟨_,rfl⟩)),writer,live,z,load,good⟩,?_⟩
    intro r hr
    cases Option.some.inj hr
    exact good
  · contradiction

private theorem writes (mode : Correctness) (x : Field) (valid : x.type.lo ≤ 2 ∧ 2 ≤ x.type.hi) :
    (holds x).flip.Preserved mode (fun _ => True) := by
  rintro b a h ⟨r,phase,live,_⟩ nv
  rcases phase with rfl | ⟨v,rfl⟩
  · obtain ⟨t,w,ready,loaded,_⟩ := store live valid
    have next := Physical.write w
    refine ⟨⟨_,_,_,next⟩,?_⟩
    intro d u fs actual
    obtain ⟨rfl,rfl,rfl⟩ := next.unique actual
    exact ⟨rfl,0,fun _ => Nat.lt_succ_self _,⟨r,.inr ⟨_,rfl⟩,ready,2,loaded,.inr rfl⟩,by simp⟩
  · contradiction

theorem parallel (mode : Correctness) (x : Field) (h : Radium.Heap)
    (live : Available h x) (initial : x.load h = some 0)
    (valid : x.type.lo ≤ 2 ∧ 2 ≤ x.type.hi) :
    Guarantee mode (.seq (.fork (.write x 2)) (fun _ => reader x)) h eitherValue :=
  Parallel.guarantee (a := ⟨reader x,3⟩) (b := ⟨.write x 2,1⟩) (reads mode x)
    (writes mode x valid) rfl rfl ⟨.inl rfl,.inl rfl,live,0,initial,.inl rfl⟩

run_meta Alaya.Language.audit [``parallel]
end SvrTest.Interleaving
