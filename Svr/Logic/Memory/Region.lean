import Svr.Semantics.Radium.Region

/-! Local rules for fully owned bytes. The frame condition works both
between separate allocations and between fields within an allocation.
Padding and uninitialized bytes are ordinary physical poison bytes. -/
namespace Svr.Logic.Memory
open Svr.Semantics.Radium

def record (base : Int) (k : Kind) (v : Value) : Allocation := ⟨base,v.length,k,some (bytes v)⟩

def Block (h : Heap) (id : Nat) (base : Int) (k : Kind) (v : Value) : Prop :=
  h.blocks[id]? = some (record base k v)

structure At (h : Heap) (a : Region) (v : Value) : Prop where
  aligned : a.loc.aligned a.layout = true
  size : v.length = a.layout.size
  backing : ∃ id base k, ∃ pre post : Value,
    a.loc.provenance = .alloc id ∧ a.loc.addr = base + pre.length ∧
    Block h id base k (pre ++ v ++ post)

def Preserves (h t : Heap) (a : Region) : Prop :=
  ∀ {b v}, a.Apart b → At h b v → At t b v

def Shape (h : Heap) := h.blocks.map fun b => (b.base,b.size,b.kind,b.contents.isSome)

variable {h t : Heap} {a b : Region} {v u : Value}

theorem At.bound (ha : At h a v) : ∃ id < h.blocks.length, a.loc.provenance = .alloc id := by
  obtain ⟨id, _, _, _, _, hp, _, ok⟩ := ha.backing
  exact ⟨id, (List.getElem?_eq_some_iff.mp ok).choose, hp⟩

private theorem bounds {id base k pre post} (ha : At h a v)
    (tag : a.loc.provenance = .alloc id) (pos : a.loc.addr = base + (pre : Value).length)
    (ok : Block h id base k (pre ++ v ++ post)) :
    h.inBounds a.loc a.layout.size = true := by
  unfold Block at ok
  simp [Heap.inBounds, tag, ok, Allocation.contains, Allocation.limit, record, pos, ha.size]
  omega

theorem At.live (ha : At h a v) :
    h.alive a.loc ∧ h.inBounds a.loc a.layout.size := by
  obtain ⟨id,base,k,pre,post,tag,pos,block⟩ := ha.backing
  refine ⟨?_,bounds ha tag pos block⟩
  unfold Block at block
  simp [Heap.alive,tag,block,record]

theorem At.read (ha : At h a v) : a.read h = some v := by
  obtain ⟨id, base, k, pre, post, tag, pos, ok⟩ := ha.backing
  have fits := bounds ha tag pos ok
  have index : (a.loc.addr - base).toNat = (bytes pre).length := by rw [bytes_length]; omega
  have load := load_at (bytes pre) (bytes post) v
  rw [ha.size] at load
  unfold Block at ok
  simp only [bytes_length, List.append_assoc] at load index
  simp [Region.read, Heap.read, Heap.access, ha.aligned, fits, tag, ok, guard,
    record, index, load]

theorem At.agree (ha : At h a v) (hb : At h a u) : v = u :=
  Option.some.inj (ha.read.symm.trans hb.read)

private theorem outside (pre old new' post : Value) (same : new'.length = old.length)
    (i n : Nat) (other : i+n ≤ pre.length ∨ pre.length + old.length ≤ i) :
    ((pre ++ new' ++ post).drop i).take n = ((pre ++ old ++ post).drop i).take n := by
  rcases other with left | right
  · have hi : i ≤ pre.length := by omega
    have hn : n ≤ (pre.drop i).length := by simp; omega
    simp only [List.append_assoc, List.drop_append_of_le_length hi, List.take_append_of_le_length hn]
  · have ho : (pre ++ old).length ≤ i := by simpa
    have hn : (pre ++ new').length ≤ i := by simpa [same]
    rw [List.drop_append, List.drop_append (l₁ := pre ++ old),
      List.drop_eq_nil_of_le hn, List.drop_eq_nil_of_le ho]
    simp [same]

private theorem decompose (full v : Value) (i : Nat) (bound : i+v.length ≤ full.length)
    (eq : (full.drop i).take v.length = v) :
    ∃ pre post, pre.length = i ∧ full = pre ++ v ++ post := by
  refine ⟨full.take i, full.drop (i+v.length), by simp; omega, ?_⟩
  calc
    full = full.take (i + v.length) ++ full.drop (i + v.length) := (List.take_append_drop ..).symm
    _ = _ := by rw [List.take_add, eq]

private theorem preserve {id base k pre post} (ha : At h a v)
    (tag : a.loc.provenance = .alloc id) (pos : a.loc.addr = base + (pre : Value).length)
    (block : Block h id base k (pre ++ v ++ post))
    (same : u.length = v.length) :
    Preserves h ⟨h.blocks.set id (record base k (pre ++ u ++ post))⟩ a := by
  intro b w other hb
  obtain ⟨j, x, m, left, right, tp, addr, old⟩ := hb.backing
  refine ⟨hb.aligned, hb.size, ?_⟩
  by_cases ne : id ≠ j
  · exact ⟨j,x,m,left,right,tp,addr,by simpa [Block,ne] using old⟩
  have : id = j := by omega
  subst j
  have eq := Option.some.inj (block.symm.trans old)
  have hx := congrArg Allocation.base eq
  change base = x at hx
  subst x
  have data := congrArg Allocation.contents eq
  have full : pre ++ v ++ post = left ++ w ++ right := by
    have cells := congrArg (List.map Cell.byte) (Option.some.inj data)
    simpa [record, bytes, Function.comp_def] using cells
  have sep : left.length + w.length ≤ pre.length ∨ pre.length + v.length ≤ left.length := by
    simp only [Region.Apart, tag, tp, ne_eq, not_true_eq_false, false_or, pos, addr,
      ← ha.size, ← hb.size] at other
    omega
  have slice := outside pre v u post same left.length w.length sep
  rw [full] at slice
  simp only [List.append_assoc, List.drop_left, List.take_left] at slice
  have len := congrArg List.length full
  simp only [List.length_append] at len
  obtain ⟨p,q,sz,built⟩ := decompose _ _ _ (by simp only [List.length_append]; omega) slice
  refine ⟨id,base,k,p,q,tp,by rw [addr,sz],?_⟩
  rw [← built, ← List.append_assoc]
  exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp block).choose

open Svr.Semantics in
theorem aligned_shift {p : Radium.Loc} {l : Radium.Layout} (base : p.aligned l)
    {i : Nat} {d : Radium.Layout} (offset : d.align ∣ i) (align : d.align ∣ l.align) :
    (p.shift i).aligned d := by
  have baseAligned : (l.align : Int) ∣ p.addr := Int.dvd_of_emod_eq_zero
    (by simpa [Radium.Loc.aligned] using base)
  have off : (d.align : Int) ∣ (i : Int) := by exact_mod_cast offset
  have al : (d.align : Int) ∣ (l.align : Int) := by exact_mod_cast align
  have div := Int.dvd_add (Int.dvd_trans al baseAligned) off
  simpa [Radium.Loc.aligned,Radium.Loc.shift] using Int.emod_eq_zero_of_dvd div

/-- A store at a known offset replaces exactly the named subrange of
the concrete allocation, including when the old bytes are poison. -/
theorem At.writeIn {id base k pre post} (ha : At h a v) (width : u.length = a.layout.size)
    (tag : a.loc.provenance = .alloc id) (pos : a.loc.addr = base + (pre : Value).length)
    (ok : Block h id base k (pre ++ v ++ post)) :
    ∃ t, a.write h u = some t ∧ Block t id base k (pre ++ u ++ post) ∧
      Preserves h t a ∧ Shape t = Shape h := by
  have fits := bounds ha tag pos ok
  have index : (a.loc.addr - base).toNat = (bytes pre).length := by rw [bytes_length]; omega
  have same := width.trans ha.size.symm
  have store := store_at (bytes pre) (bytes post) v u same
  have valid := (List.getElem?_eq_some_iff.mp ok).choose
  refine ⟨⟨h.blocks.set id (record base k (pre ++ u ++ post))⟩, ?_,
    List.getElem?_set_self valid,
    preserve ha tag pos ok same, ?_⟩
  · unfold Block at ok
    simp only [bytes_length, List.append_assoc] at store index
    simp [Region.write, Heap.write, Heap.access, ha.aligned, fits, tag, ok, guard, width,
      record, index, store, ha.size]
  · apply List.ext_getElem?
    intro i
    by_cases ne : id ≠ i
    · simp [Shape, ne]
    · have : id = i := by omega
      subst i
      unfold Block at ok
      simp [Shape, valid, record, same, (List.getElem?_eq_some_iff.mp ok).choose_spec]

theorem At.write (ha : At h a v) (width : u.length = a.layout.size) :
    ∃ t, a.write h u = some t ∧ At t a u ∧ Preserves h t a ∧ Shape t = Shape h := by
  obtain ⟨id,base,k,pre,post,tag,pos,ok⟩ := ha.backing
  obtain ⟨t,w,block,keep,shape⟩ := ha.writeIn width tag pos ok
  exact ⟨t,w,⟨ha.aligned,width,id,base,k,pre,post,tag,pos,block⟩,keep,shape⟩

end Svr.Logic.Memory
