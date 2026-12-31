import Svr.Logic.Memory.Region

/-! Address space is finite. A reservation consumes at most the size plus
one alignment unit. Our interpreter allocates above the live blocks
and never reuses an allocation identity. -/
namespace Svr.Logic.Memory
open Svr.Semantics.Radium

def Room (h : Heap) (n : Nat) := (h.high : Int) + n < IntType.usize.max

def Before (first : Nat) (a : Region) := ∃ id < first, a.loc.provenance = .alloc id

variable {h t : Heap} {n m : Nat}

theorem Room.mono (r : Room h n) (le : m ≤ n) : Room h m := by unfold Room at *; omega

private def upper (xs : List Allocation) (n : Nat) :=
  xs.foldl (fun i b => max i b.liveLimit) n

private theorem upper_le (xs : List Allocation) (n : Nat) :
    n ≤ upper xs n ∧ ∀ b ∈ xs, b.liveLimit ≤ upper xs n := by
  induction xs generalizing n with
  | nil => simp [upper]
  | cons a xs ih =>
    obtain ⟨ge, all⟩ := ih (max n a.liveLimit)
    rw [show upper (a :: xs) n = upper xs (max n a.liveLimit) from rfl]
    refine ⟨by omega, ?_⟩
    rintro b hb
    rcases List.mem_cons.mp hb with rfl | mem
    · omega
    · exact all b mem

private theorem upper_bound (xs : List Allocation) (n limit : Nat) (init : n ≤ limit)
    (all : ∀ b ∈ xs, b.liveLimit ≤ limit) : upper xs n ≤ limit := by
  induction xs generalizing n with
  | nil => exact init
  | cons a xs ih =>
    exact ih _ (Nat.max_le.mpr ⟨init,all a (by simp)⟩) (fun b h => all b (by simp [h]))

theorem high_mono (same : ∀ i info, t.active i = some info → h.active i = some info) :
    t.high ≤ h.high := by
  refine upper_bound _ _ _ (upper_le h.blocks 1).1 ?_
  intro b mem
  obtain ⟨i,eq⟩ := List.mem_iff_getElem?.mp mem
  by_cases live : b.contents.isSome = true
  · have seen : h.active i = some (b.base,b.size,b.kind) := same i _ (by simp [Heap.active,eq,live])
    obtain ⟨a,lookup,info⟩ := Option.bind_eq_some_iff.mp seen
    split at info
    · rename_i present
      obtain ⟨base,size,_⟩ := Prod.mk.inj (Option.some.inj info) |>.imp_right Prod.mk.inj
      have top : a.liveLimit ≤ h.high := (upper_le h.blocks 1).2 a (List.mem_of_getElem? lookup)
      simpa [Allocation.liveLimit,Allocation.limit,present,live,base,size] using top
    · contradiction
  · simp [Allocation.liveLimit,live]

theorem active_high (same : t.active = h.active) : t.high = h.high :=
  Nat.le_antisymm (high_mono (fun i z e => by rwa [← same])) (high_mono (fun i z e => by rwa [same]))

theorem Room.restore (room : Room h n) (same : t.active = h.active) : Room t n := by
  unfold Room; rw [active_high same]; exact room

theorem shape_active (same : Shape t = Shape h) : t.active = h.active := by
  let active := fun (p : Int × Nat × Kind × Bool) =>
    if p.2.2.2 then some (p.1,p.2.1,p.2.2.1) else none
  have eq (a : Heap) (i : Nat) : a.active i = (Shape a)[i]?.bind active := by
    simp only [Shape,List.getElem?_map]
    unfold Heap.active
    cases a.blocks[i]? <;> rfl
  funext i
  rw [eq,eq,same]

theorem shape_length (same : Shape t = Shape h) : t.blocks.length = h.blocks.length := by
  simpa only [Shape,List.length_map] using congrArg List.length same

theorem shape_high (same : Shape t = Shape h) : t.high = h.high :=
  active_high (shape_active same)

theorem At.close_outside {a : Region} {v : Value} {span : StackSpan}
    (outside : ∀ i, a.loc.provenance = .alloc i → span.contains i = false)
    (own : At h a v) : At (h.close span) a v := by
  obtain ⟨id,base,k,pre,post,tag,pos,block⟩ := own.backing
  exact ⟨own.aligned,own.size,id,base,k,pre,post,tag,pos,
    (Heap.close_outside (outside id tag)).trans block⟩

theorem At.close {a : Region} {v : Value} {span : StackSpan}
    (old : Before span.first a) (own : At h a v) : At (h.close span) a v := by
  obtain ⟨j,lt,eq⟩ := old
  apply own.close_outside
  intro i tag
  cases Provenance.alloc.inj (tag.symm.trans eq)
  simp [StackSpan.contains, Nat.not_le.mpr lt]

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
  restore : k = .stack → (t.close ⟨h.blocks.length,1⟩).active = h.active
  earlier : ∀ i < h.blocks.length, t.blocks[i]? = h.blocks[i]?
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
    by_cases live : b.contents.isSome = true
    · have less : b.liveLimit ≤ h.high := (upper_le h.blocks 1).2 b hb
      simp [Allocation.liveLimit,live] at less
      simp [Allocation.disjoint, show b.limit ≤ h.address l by omega]
    · simp [Allocation.disjoint,show b.contents = none by simpa using live]
  let p : Loc := ⟨.alloc h.blocks.length, h.address l⟩
  let t : Heap := ⟨h.blocks ++ [record p.addr k v]⟩
  have own : Block t h.blocks.length p.addr k v := by simp [Block,t]
  refine ⟨p,t,?_, ⟨⟨aligned,width,h.blocks.length,p.addr,k,[],[],rfl,by simp,by simpa using own⟩,
    own,rfl,by simp [t],pos,last,?_,?_,?_,?_⟩⟩
  · have hk : (k != .heap || l.size != 0) = true := by simpa
    simp [Heap.allocate,Heap.allocateAt,layout,aligned,width,guard,show 0 < h.address l by omega,last,hk,apart,p,t,record]
  · simp only [t,Heap.high,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change max h.high (record p.addr k v).liveLimit ≤ h.high + Heap.LayoutCost l
    simp [record,p,Allocation.liveLimit,Allocation.limit,Heap.LayoutCost,width]
    omega
  · intro stack
    funext i
    by_cases lt : i < h.blocks.length
    · unfold Heap.active
      rw [Heap.close_old (span := ⟨h.blocks.length,1⟩) lt,List.getElem?_append_left lt]
    · rw [Heap.active_close]
      by_cases last : i = h.blocks.length
      · simp [t,Heap.active,record,last,stack,Option.filter,StackSpan.contains]
      · have high : (h.blocks ++ [record p.addr k v]).length ≤ i := by simp; omega
        simp [t,Heap.active,List.getElem?_eq_none high,List.getElem?_eq_none (Nat.le_of_not_gt lt)]
  · exact fun i lt => List.getElem?_append_left lt
  · intro a w aw
    obtain ⟨i,x,k,pre,post,tag,offset,atBlock⟩ := aw.backing
    refine ⟨aw.aligned,aw.size,i,x,k,pre,post,tag,offset,?_⟩
    exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp atBlock).choose).trans atBlock

end Svr.Logic.Memory
