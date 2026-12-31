import Svr.Logic.Typing.Ownership

/-! A caller can keep any disjoint claim on an older allocation. New heap
blocks also survive the current stack scope. An allocation number alone
never authorizes retaining a newly created stack slot. -/
namespace Svr.Logic.Memory
open Svr.Semantics Radium

def Asset.provenance : Asset → Provenance
  | .bytes a _ => a.loc.provenance
  | .allocation id .. => .alloc id

def Older (n : Nat) : Asset → Prop
  | .bytes a _ => Before n a
  | .allocation id .. => id < n

def OnHeap (h : Heap) (a : Asset) :=
  ∃ i addr size, a.provenance = .alloc i ∧ h.active i = some (addr,size,.heap)

def Survives (h : Heap) (first : Nat) (a : Asset) := Older first a ∨ OnHeap h a

variable {a : Asset} {h t : Heap} {m n : Nat}

theorem Older.iff : Older n a ↔ ∃ i < n, a.provenance = .alloc i := by
  cases a with
  | bytes => rfl
  | allocation => simp [Older,Asset.provenance]

theorem Survives.later (ok : Survives h m a) (le : m ≤ n) : Survives h n a := by
  refine ok.imp_left fun prior => ?_
  obtain ⟨i,lt,eq⟩ := Older.iff.mp prior
  exact Older.iff.mpr ⟨i,Nat.lt_of_lt_of_le lt le,eq⟩

theorem Survives.both (left : Survives h m a) (right : Survives h n a) :
    Survives h (min m n) a := by
  cases Nat.le_total m n with
  | inl le => rwa [Nat.min_eq_left le]
  | inr le => rwa [Nat.min_eq_right le]

theorem Survives.transfer (ok : Survives h m a)
    (same : ∀ i x z, h.active i = some (x,z,.heap) → t.active i = some (x,z,.heap)) :
    Survives t m a := by
  refine ok.imp_right fun live => ?_
  obtain ⟨i,x,z,tag,act⟩ := live
  exact ⟨i,x,z,tag,same _ _ _ act⟩

theorem Survives.change (ok : Survives h m a) (same : t.active = h.active) :
    Survives t m a :=
  ok.transfer (by rw [same]; simp)

theorem Survives.close (ok : Survives h m a) (n : StackSpan) :
    Survives (h.close n) m a :=
  ok.transfer fun i _ _ act => by simp [Heap.active_close,act,Option.filter]

theorem Survives.enter {n : StackSpan} (ok : Survives h m a) (restore : (t.close n).active = h.active) :
    Survives t m a := by
  refine ok.transfer fun i x z active => ?_
  rw [← restore,Heap.active_close] at active
  exact (Option.filter_eq_some_iff.mp active).1

private theorem sameBlock {i : Nat} (active : ∃ x z, h.active i = some (x,z,.heap)) (n : StackSpan) :
    (h.close n).blocks[i]? = h.blocks[i]? := by
  obtain ⟨x,z,p⟩ := active
  obtain ⟨b,eq,live⟩ := Option.bind_eq_some_iff.mp p
  split at live
  · obtain ⟨_,_,kind⟩ := (Prod.mk.inj (Option.some.inj live)).imp_right Prod.mk.inj
    simp [Heap.close,List.getElem?_mapIdx,eq,kind]
  · contradiction

theorem Survives.kept {n : StackSpan} (ok : Survives h n.first a) (live : a.holds h) :
    a.holds (h.close n) := by
  have lookup (j) (tag : a.provenance = .alloc j) :
      (h.close n).blocks[j]? = h.blocks[j]? := by
    rcases ok with old | ⟨i,x,z,eq,active⟩
    · obtain ⟨i,lt,eq⟩ := Older.iff.mp old
      cases Provenance.alloc.inj (tag.symm.trans eq)
      exact Heap.close_old lt
    · cases Provenance.alloc.inj (tag.symm.trans eq)
      exact sameBlock ⟨x,z,active⟩ n
  cases a with
  | bytes =>
    obtain ⟨w,p,q⟩ := live
    obtain ⟨i,b,k,l,r,tag,addr,block⟩ := p.backing
    exact ⟨w,⟨p.aligned,p.size,i,b,k,l,r,tag,addr,(lookup i tag).trans block⟩,q⟩
  | allocation i =>
    rwa [Asset.holds,Heap.active,lookup i rfl]

end Svr.Logic.Memory
