import Svr.Logic.Memory.Copy
import Alaya.Language.Audit

namespace SvrTest.Buffer
open Svr.Semantics Svr.Semantics.Radium Svr.Logic.Memory Svr.Logic.Memory.Buffer

private def u16 : Svr.Rust.ScalarType := ⟨⟨2,2⟩,false,.integer⟩
private def layout := u16.layout.physical.array 4
private def fresh : Value := List.replicate layout.size .poison

/-- Two appends and an overwrite followed by a pop. The popped element
leaves bytes in the spare capacity. Even in the presence of another
allocation, we can return all bytes to the allocator exactly once. -/
theorem cycle (h : Heap) (room : Room h (Heap.LayoutCost layout)) :
    ∃ x : HeapSlot, ∃ t u v w done,
      h.allocate .heap layout fresh = some (x.loc,t) ∧
      (slot x u16 0).load t = none ∧
      (slot x u16 0).store t 11 = some u ∧
      (slot x u16 1).store u 22 = some v ∧
      (slot x u16 0).store v 33 = some w ∧
      (slot x u16 0).load w = some 33 ∧
      (slot x u16 1).load w = some 22 ∧
      w.free .heap x.loc layout = some done ∧ done.free .heap x.loc layout = none ∧
      ∀ a : Asset, a.holds h → a.holds done := by
  obtain ⟨x,t,eq,made,c⟩ := HeapSlot.create room (by decide) (v := fresh) rfl (by decide)
  have l : LayoutOf x u16 4 := ⟨eq,by decide,by decide,by decide⟩
  obtain ⟨u,_,s1,ou,init1,k1,h1⟩ :=
    write (xs := []) (ys := []) (z := 11) l c.owned (empty ..) (by decide) (by decide)
  obtain ⟨v,_,s2,ov,init2,k2,h2⟩ :=
    write (xs := [11]) (ys := []) (z := 22) l ou init1 (by decide) (by decide)
  obtain ⟨w,bytes,s3,ow,init3,k3,h3⟩ :=
    write (xs := []) (ys := [11,22]) (z := 33) l ov init2 (by decide) (by decide)
  have pop := (read (xs := [33]) (a := 22) (ys := []) l ow init3).1
  have shortened : Contents u16 [33] bytes :=
    Contents.forget (ys := [22]) init3
  have first := (read (xs := []) (a := 33) (ys := []) l ow shortened).1
  obtain ⟨done,step,gone⟩ := ow.release
  rw [eq] at step
  refine ⟨x,t,u,v,w,done,made,?_,s1,s2,s3,first,pop,step,eq ▸ gone.retired.2,?_⟩
  · have here : At t (slot x u16 0).region [.poison,.poison] := by
      refine ⟨?_,rfl,x.id,x.base,.heap,[],List.replicate 6 .poison,rfl,?_,c.owned.whole⟩
      · have aligned := c.owned.bytes.aligned
        simp [HeapSlot.region,eq] at aligned
        simpa [slot,Field.region,Loc.offset,Loc.shift,layout,Layout.array,Loc.aligned,Layout.align]
          using aligned
      · simp [slot,Field.region,HeapSlot.loc,Loc.offset,Loc.shift]
    simp only [Field.load,here.read]
    rfl
  · intro a live
    obtain ⟨old,ticket,apart⟩ := c.frame live (Contents u16 [])
    apply gone.frame ow ticket apart
    exact HeapSlot.preserve apart k3 (shape_active h3)
      (HeapSlot.preserve apart k2 (shape_active h2) (HeapSlot.preserve apart k1 (shape_active h1) old))

private def within : Option (List Int) := do
  let (p,h) ← Heap.empty.allocate .heap layout (encode u16 [13,27,0,0])
  let l := u16.layout.physical
  guard (Region.copy h p (p.offset l 1) l 2).isNone
  guard (Region.copy h p (p.offset l 3) l 2).isNone
  guard (Region.copy h p (p.shift 3) l 1).isNone
  let t ← Region.copy h p (p.offset l 2) l 2
  (List.range 4).mapM fun i : Nat => Field.load ⟨p.offset l i,u16⟩ t

-- The machine may copy disjoint ranges within one allocation, even
-- though the current rule for clients uses two allocation tickets.
#guard within == some [13,27,13,27]

run_meta Alaya.Language.audit [``cycle, ``Buffer.copy, ``Buffer.write, ``Buffer.read, ``Contents.bound]

end SvrTest.Buffer
