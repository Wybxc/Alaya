import Svr.Logic.Memory

/-! Address space is finite. A reservation consumes at most the size plus
one alignment unit. Our interpreter allocates above the high-water mark
and never reuses an allocation identity. -/
namespace Svr.Logic.Memory
open Svr.Semantics.Radium

def Room (h : Heap) (n : Nat) := (h.high : Int) + n < IntType.usize.max

def Under (h : Heap) (a : Region) := ∃ id < h.blocks.length, a.loc.provenance = .alloc id

variable {h t : Heap} {n m : Nat}

theorem Room.mono (r : Room h n) (le : m ≤ n) : Room h m := by unfold Room at *; omega

private def upper (xs : List Allocation) (n : Nat) :=
  xs.foldl (fun i b => max i b.limit.toNat) n

private theorem upper_le (xs : List Allocation) (n : Nat) :
    n ≤ upper xs n ∧ ∀ b ∈ xs, b.limit.toNat ≤ upper xs n := by
  induction xs generalizing n with
  | nil => simp [upper]
  | cons a xs ih =>
    obtain ⟨ge, all⟩ := ih (max n a.limit.toNat)
    rw [show upper (a :: xs) n = upper xs (max n a.limit.toNat) from rfl]
    refine ⟨by omega, ?_⟩
    rintro b hb
    rcases List.mem_cons.mp hb with rfl | mem
    · omega
    · exact all b mem

private theorem same_upper {xs ys : List Allocation}
    (same : xs.map (fun b => (b.base,b.size)) =
      ys.map (fun b => (b.base,b.size))) (n : Nat) :
    upper xs n = upper ys n := by
  induction xs generalizing ys n with
  | nil => cases ys <;> simp_all [upper]
  | cons a xs ih =>
    cases ys with
    | nil => simp at same
    | cons b ys =>
      simp at same
      obtain ⟨⟨hb, hs⟩, tail⟩ := same
      have eq : a.limit = b.limit := by simp [Allocation.limit,hb,hs]
      exact (show upper xs (max n a.limit.toNat) = upper ys (max n b.limit.toNat) by rw [eq, ih tail])

theorem shape_high (same : Shape t = Shape h) : t.high = h.high :=
  same_upper (by
    have eq := congrArg (List.map fun p => (p.1,p.2.1)) same
    simpa [Shape,Function.comp_def] using eq) 1

@[simp] theorem close_high (h : Heap) (first : Nat) : (h.close first).high = h.high := by
  refine same_upper ?_ _
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map,Heap.close,List.getElem?_mapIdx]
  cases h.blocks[i]? with
  | none => rfl
  | some a =>
    simp only [Option.map_some]
    split <;> rfl

theorem At.close {a : Region} {v : Value} {first : Nat}
    (old : Under ⟨h.blocks.take first⟩ a) (own : At h a v) : At (h.close first) a v := by
  obtain ⟨id,base,k,pre,post,tag,pos,block⟩ := own.backing
  obtain ⟨j,lt,eq⟩ := old
  cases Provenance.alloc.inj (tag.symm.trans eq)
  simp only [List.length_take] at lt
  exact ⟨own.aligned,own.size,id,base,k,pre,post,tag,pos,(Heap.close_old (by omega)).trans block⟩

theorem address_spec (h : Heap) (l : Layout) :
    h.high ≤ h.address l ∧ h.address l ≤ h.high + l.align ∧
    (⟨.alloc h.blocks.length, h.address l⟩ : Loc).aligned l := by
  have pos : 0 < l.align := Nat.pow_pos (by decide)
  have eq := Nat.mod_add_div (h.high + l.align - 1) l.align
  rw [Nat.mul_comm l.align] at eq
  have less := Nat.mod_lt (h.high + l.align - 1) pos
  unfold Heap.address
  exact ⟨by omega, by omega, by simp [Loc.aligned]⟩

structure Fresh (h t : Heap) (p : Loc) (l : Layout) (k : Kind) (v : Value) : Prop where
  owned : At t ⟨p,l⟩ v
  kind : Block t h.blocks.length p.addr k v
  id : p.provenance = .alloc h.blocks.length
  length : t.blocks.length = h.blocks.length + 1
  positive : 0 < p.addr
  limit : p.addr + (l.size : Int) < IntType.usize.max
  room : t.high ≤ h.high + Heap.LayoutCost l
  frame : ∀ {a w}, At h a w → At t a w

theorem allocate {l : Layout} {v : Value} {k : Kind}
    (space : Room h (Heap.LayoutCost l)) (layout : l.wellFormed)
    (width : v.length = l.size) (kind : k ≠ .heap ∨ l.size ≠ 0) :
    ∃ p t, h.allocate k l v = some (p,t) ∧ Fresh h t p l k v := by
  obtain ⟨le,hi,aligned⟩ := address_spec h l
  have first : 1 ≤ h.high := (upper_le h.blocks 1).1
  have pos : 0 < (h.address l : Int) := by omega
  have last : (h.address l : Int) + l.size < IntType.usize.max := by
    unfold Room Heap.LayoutCost at space
    omega
  have apart : h.blocks.all (·.disjoint (h.address l) l.size) = true := by
    apply List.all_eq_true.mpr
    intro b hb
    have less : b.limit.toNat ≤ h.high := (upper_le h.blocks 1).2 b hb
    simp [Allocation.disjoint, show b.limit ≤ h.address l by omega]
  let p : Loc := ⟨.alloc h.blocks.length, h.address l⟩
  let t : Heap := ⟨h.blocks ++ [record p.addr k v]⟩
  have own : Block t h.blocks.length p.addr k v := by simp [Block,t]
  refine ⟨p,t,?_, ⟨⟨aligned,width,h.blocks.length,p.addr,k,[],[],rfl,by simp,by simpa using own⟩,
    own,rfl,by simp [t],pos,last,?_,?_⟩⟩
  · have hk : (k != .heap || l.size != 0) = true := by simpa
    simp [Heap.allocate,Heap.allocateAt,layout,aligned,width,guard,show 0 < h.address l by omega,last,hk,apart,p,t,record]
  · simp only [t,Heap.high,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change max h.high (record p.addr k v).limit.toNat ≤ h.high + Heap.LayoutCost l
    simp only [record,p,Allocation.limit,Heap.LayoutCost,width]
    omega
  · intro a w aw
    obtain ⟨i,x,k,pre,post,tag,offset,atBlock⟩ := aw.backing
    refine ⟨aw.aligned,aw.size,i,x,k,pre,post,tag,offset,?_⟩
    exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp atBlock).choose).trans atBlock

end Svr.Logic.Memory
