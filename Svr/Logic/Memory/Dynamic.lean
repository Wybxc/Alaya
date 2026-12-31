import Svr.Logic.Memory.Frame

/-! Allocation and deallocation on the physical heap. A deallocation
requires both an allocation ticket and the entire byte region. A stale
provenance stays retired even when the numerical address is reused. -/
namespace Svr.Logic.Memory
open Svr.Semantics.Radium

structure HeapSlot where
  id : Nat
  base : Int
  layout : Layout
  deriving DecidableEq, Repr

namespace HeapSlot

def loc (x : HeapSlot) : Loc := ⟨.alloc x.id,x.base⟩
def region (x : HeapSlot) : Region := ⟨x.loc,x.layout⟩
def ticket (x : HeapSlot) : Asset := .allocation x.id x.base x.layout.size .heap
def data (x : HeapSlot) (P : Value → Prop) : Asset := .bytes x.region P

structure Owns (x : HeapSlot) (h : Heap) (v : Value) : Prop where
  positive : 0 < x.layout.size
  ticket : x.ticket.holds h
  bytes : At h x.region v

structure Freed (x : HeapSlot) (h t : Heap) : Prop where
  length : t.blocks.length = h.blocks.length
  gone : t.active x.id = none
  others : ∀ i, i ≠ x.id → t.blocks[i]? = h.blocks[i]?
  high : t.high ≤ h.high

variable {h t : Heap} {x : HeapSlot} {v : Value}

theorem Owns.whole (o : x.Owns h v) : Block h x.id x.base .heap v := by
  obtain ⟨id,base,k,pre,post,tag,pos,block⟩ := o.bytes.backing
  change Provenance.alloc x.id = .alloc id at tag
  cases Provenance.alloc.inj tag
  have present : h.active x.id = some (x.base,x.layout.size,.heap) := o.ticket
  unfold Block at block
  simp [Heap.active,block,record] at present
  obtain ⟨rfl,width,rfl⟩ := present
  change x.base = x.base + pre.length at pos
  have len : v.length = x.layout.size := o.bytes.size
  have left : pre.length = 0 := by omega
  have right : post.length = 0 := by omega
  simpa [Block,List.length_eq_zero_iff.mp left,List.length_eq_zero_iff.mp right] using block

theorem Owns.release (o : x.Owns h v) :
    ∃ t, h.free .heap x.loc x.layout = some t ∧ x.Freed h t := by
  have block := o.whole
  have width : v.length = x.layout.size := o.bytes.size
  have aligned : x.loc.aligned x.layout = true := o.bytes.aligned
  let t : Heap := ⟨h.blocks.set x.id {record x.base .heap v with contents := none}⟩
  have ok := (List.getElem?_eq_some_iff.mp block).choose
  have others (i) (ne : i ≠ x.id) : t.blocks[i]? = h.blocks[i]? := by simp [t,Ne.symm ne]
  have gone : t.active x.id = none := by
    simp [Heap.active,t,List.getElem?_set_self ok]
  refine ⟨t,?_,⟨by simp [t],gone,others,?_⟩⟩
  · have all : (Svr.Semantics.Radium.bytes v).all (Cell.writable .sc) = true := by
      simp [Svr.Semantics.Radium.bytes,Cell.writable]
    unfold Block at block
    have nz := Nat.ne_of_gt o.positive
    have writable := List.all_eq_true.mp all
    unfold loc at aligned
    simp [Heap.free,loc,block,record,aligned,width,nz,guard,t]
    rw [ite_eq_left writable]
    rfl
  · refine high_mono fun i info eq => ?_
    by_cases e : i = x.id
    · rw [e,gone] at eq; contradiction
    · rwa [Heap.active,others i e] at eq

theorem Freed.retired (f : x.Freed h t) :
    ¬ x.ticket.holds t ∧ t.free .heap x.loc x.layout = none := by
  have gone := f.gone
  constructor
  · change t.active x.id ≠ some _
    simp [gone]
  · unfold Heap.active at gone
    cases e : t.blocks[x.id]? with
    | none => simp [Heap.free,loc,e]
    | some a =>
      have dead : a.contents = none := by
        cases c : a.contents <;> simp_all only [Option.bind_some,Option.isSome_some,
          ite_true,reduceCtorEq]
      simp [Heap.free,loc,e,dead]

theorem Freed.keeps (f : x.Freed h t) {r w} (old : At h r w)
    (apart : r.loc.provenance ≠ .alloc x.id) : At t r w := by
  obtain ⟨i,b,k,l,u,tag,pos,block⟩ := old.backing
  have ne : i ≠ x.id := fun same => apart (same ▸ tag)
  exact ⟨old.aligned,old.size,i,b,k,l,u,tag,pos,(f.others i ne).trans block⟩

/-- All positive subregions of a block overlap its entire range. For
an empty subregion the allocation ticket rules out observing it across
a deallocation. -/
theorem Owns.disjoint (o : x.Owns h v) {r w} (old : At h r w)
    (empty : r.layout.size = 0 → r.loc.provenance ≠ .alloc x.id)
    (apart : x.region.Apart r) : r.loc.provenance ≠ .alloc x.id := by
  intro eq
  have positive : r.layout.size ≠ 0 := fun z => empty z eq
  obtain ⟨i,b,k,l,u,tag,pos,block⟩ := old.backing
  cases Provenance.alloc.inj (tag.symm.trans eq)
  have same := Option.some.inj (block.symm.trans o.whole)
  have base : b = x.base := congrArg Allocation.base same
  have size : (l ++ w ++ u).length = v.length := congrArg Allocation.size same
  have width : v.length = x.layout.size := o.bytes.size
  have sub := old.size
  simp only [List.length_append] at size
  rcases apart with ne | bounds
  · exact ne eq.symm
  · simp only [region,loc] at bounds
    omega

theorem Freed.frame (f : x.Freed h t) (o : x.Owns h v) {a : Asset} {P : Value → Prop}
    (ticket : x.ticket.apart a) (bytes : (x.data P).apart a) (old : a.holds h) : a.holds t := by
  cases a with
  | allocation i =>
    have ne : x.id ≠ i := ticket
    rwa [Asset.holds,Heap.active,f.others i ne.symm]
  | bytes =>
    obtain ⟨w,live,value⟩ := old
    exact ⟨w,f.keeps live (o.disjoint live ticket bytes),value⟩

/-- Preserving all bytes outside the owned allocation is enough to
preserve every disjoint claim when the set of live blocks is fixed. -/
theorem preserve {a : Asset} {P : Value → Prop} (free : (x.data P).apart a)
    (keep : Preserves h t x.region) (active : t.active = h.active) (old : a.holds h) :
    a.holds t := by
  cases a with
  | allocation => rwa [Asset.holds,active]
  | bytes =>
    obtain ⟨w,live,value⟩ := old
    exact ⟨w,keep free live,value⟩

structure Created (x : HeapSlot) (h t : Heap) (v : Value) : Prop where
  fresh : Fresh h t x.loc x.layout .heap v
  index : x.id = h.blocks.length
  owned : x.Owns t v

theorem create {l : Layout} (room : Room h (Heap.LayoutCost l))
    (valid : l.wellFormed) (len : v.length = l.size) (pos : 0 < l.size) :
    ∃ x : HeapSlot, ∃ t, x.layout = l ∧ h.allocate .heap l v = some (x.loc,t) ∧ x.Created h t v := by
  obtain ⟨p,t,eq,fresh⟩ := allocate (k := .heap) room valid len (.inr (Nat.ne_of_gt pos))
  let x : HeapSlot := ⟨h.blocks.length,p.addr,l⟩
  have same : x.loc = p := by simp [x,loc,← fresh.id]
  have active : t.active x.id = some (x.base,x.layout.size,.heap) := by
    have block := fresh.kind
    unfold Block at block
    simp [x,Heap.active,block,record,len]
  refine ⟨x,t,rfl,by rw [same,eq],?_,rfl,pos,active,?_⟩
  · rw [same]
    exact fresh
  · rw [region,same]
    exact fresh.owned

theorem Created.frame (c : x.Created h t v) {a : Asset} (old : a.holds h) (P : Value → Prop) :
    a.holds t ∧ x.ticket.apart a ∧ (x.data P).apart a := by
  have prior := Asset.before old
  cases a with
  | allocation i =>
    have lt : i < h.blocks.length := prior
    refine ⟨?_,show x.id ≠ i by rw [c.index]; omega,?_⟩
    · rwa [Asset.holds,Heap.active,c.fresh.earlier i lt]
    · intro zero
      exact False.elim (Nat.ne_of_gt c.owned.positive zero)
  | bytes r =>
    obtain ⟨i,lt,e⟩ := prior
    obtain ⟨w,live,condition⟩ := old
    have diff : r.loc.provenance ≠ .alloc x.id := by rw [e,c.index]; simp; omega
    exact ⟨⟨w,c.fresh.frame live,condition⟩,fun _ => diff,Or.inl diff.symm⟩

theorem Created.restore {u : Heap} (c : x.Created h t v)
    (f : x.Freed t u) : u.active = h.active := by
  funext i
  by_cases old : i < h.blocks.length
  · have ne : i ≠ x.id := by rw [c.index]; omega
    simp only [Heap.active,f.others i ne,c.fresh.earlier i old]
  by_cases last : i = x.id
  · subst i
    rw [f.gone,Heap.active,List.getElem?_eq_none (Nat.le_of_not_gt old)]
    rfl
  · have len := c.fresh.length
    have eq := c.index
    simp [Heap.active,f.others i last,List.getElem?_eq_none (show t.blocks.length ≤ i by omega),
      List.getElem?_eq_none (Nat.le_of_not_gt old)]

def piece (x : HeapSlot) (P : Value → Prop) : Piece :=
  (Piece.single (.asset x.ticket)).join (.single (.asset (x.data P)))

theorem valid {P} : Piece.Valid h (x.piece P) ↔ ∃ v, x.Owns h v ∧ P v := by
  rw [piece,Piece.valid_join,Piece.valid_single,Piece.valid_single,Piece.single_disjoint,
    Piece.single_allows]
  constructor
  · rintro ⟨live,⟨w,backed,ok⟩,separated⟩
    have size : 0 < x.layout.size :=
      Nat.pos_iff_ne_zero.mpr fun empty => separated empty rfl
    exact ⟨w,⟨size,live,backed⟩,ok⟩
  · rintro ⟨w,o,ok⟩
    exact ⟨o.ticket,⟨w,o.bytes,ok⟩,fun zero => False.elim (Nat.ne_of_gt o.positive zero)⟩

theorem allows {a P} :
    (x.piece P).allows (.asset a) ↔ x.ticket.apart a ∧ (x.data P).apart a := by
  rw [piece,Piece.join_allows,Piece.single_allows,Piece.single_allows]
  rfl

theorem authority {P} : (x.piece P).allows (.authority h) := by
  rw [piece,Piece.join_allows,Piece.single_allows,Piece.single_allows]
  exact ⟨trivial,trivial⟩

end HeapSlot
end Svr.Logic.Memory
