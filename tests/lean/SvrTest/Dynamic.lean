import Svr.Logic.Program.Dynamic
import Alaya.Language.Audit

namespace SvrTest.Dynamic
open Noel.Ghost Svr.Logic.Memory Svr.Semantics.Radium Svr.Logic.Spatial

-- A zero-length view at the final address has no bytes but still relies
-- on a live allocation. Deallocation cannot leave such a view dangling.
example (x : HeapSlot) :
    ¬ x.ticket.apart (.bytes ⟨x.loc.shift x.layout.size,⟨0,0⟩⟩ (fun _ => True)) :=
  fun ok => ok rfl rfl

-- Independent authority and all previously owned regions survive both
-- steps, including all pending loans admitted by the execution guard.
theorem roundtrip (h : Heap) (l : Layout) (v : Value)
    (room : Room h (Heap.LayoutCost l)) (valid : l.wellFormed)
    (len : v.length = l.size) (pos : 0 < l.size) :
    ∃ p t u, h.allocate .heap l v = some (p,t) ∧ t.free .heap p l = some u ∧
      u.active = h.active ∧ u.free .heap p l = none ∧
      ∀ a : Asset, a.holds h → a.holds u := by
  obtain ⟨x,t,rfl,made,c⟩ := HeapSlot.create room valid len pos
  obtain ⟨u,gone,f⟩ := c.owned.release
  refine ⟨x.loc,t,u,made,gone,c.restore f,f.retired.2,?_⟩
  intro a held
  obtain ⟨kept,ticket,bytes⟩ := c.frame held (· = v)
  exact f.frame c.owned ticket bytes kept

run_meta Alaya.Language.audit [``roundtrip, ``createChange, ``releaseChange, ``inspectBlock,
  ``Svr.Logic.Spatial.create, ``Svr.Logic.Spatial.release,
  ``HeapSlot.Owns.whole, ``HeapSlot.Created.frame, ``HeapSlot.Freed.frame, ``HeapSlot.Freed.retired]

end SvrTest.Dynamic
