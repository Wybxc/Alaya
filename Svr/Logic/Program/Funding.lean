import Svr.Spec.HeapEffect
import Svr.Logic.Typing.Entry
import Svr.Logic.Memory.Dynamic

/-! A public bound covers heap growth separately from the temporary
stack peak. Retiring a block may decrease the high address. The identity
counter includes retired blocks and is never recovered by freeing. -/
namespace Svr.Logic.Spatial
open Svr.Semantics Svr.Rust Svr.Spec Memory
open Svr.Semantics.Radium (Heap StackSpan)

def Subactive (t h : Heap) :=
  ∀ i info, t.active i = some info → h.active i = some info

structure Funds (q : HeapEffect) (h : Heap) (reserve : Nat) : Prop where
  space : Room h (reserve + q.units)
  ids : 0 < q.units → h.blocks.length + q.units ≤ 2^64

/-- `base` is the heap obtained by closing the current frame or, for
an external observation, the heap at the call boundary. -/
structure EffectBound (q : HeapEffect) (h base t : Heap) : Prop where
  stable : q.rank = 0 → t.active = base.active
  subset : q.units = 0 → Subactive t base
  growth : t.high ≤ h.high + q.units
  history : q.known → t.blocks.length ≤ h.blocks.length + q.count

abbrev Completed (q : HeapEffect) (span : StackSpan) (h t : Heap) :=
  EffectBound q h (h.close span) t

variable {p q : HeapEffect} {n m : Nat} {span : StackSpan} {h u t v : Heap}

theorem Subactive.close (ok : Subactive t h) (span : StackSpan) :
    Subactive (t.close span) (h.close span) := by
  intro i a seen
  rw [Heap.active_close] at *
  obtain ⟨same,cond⟩ := Option.filter_eq_some_iff.mp seen
  exact Option.filter_eq_some_iff.mpr ⟨ok _ _ same,cond⟩

theorem Subactive.trans (a : Subactive v t) (b : Subactive t h) : Subactive v h :=
  fun i z e => b i z (a i z e)

theorem Subactive.of_eq (same : t.active = h.active) : Subactive t h :=
  fun i z e => by rwa [← same]

theorem Subactive.closing (h : Heap) (k : StackSpan) : Subactive (h.close k) h := by
  intro i z e
  rw [Heap.active_close] at e
  exact (Option.filter_eq_some_iff.mp e).1

private theorem count_le (os : List RustType) : os.length ≤ objectCost os := by
  induction os with
  | nil => exact Nat.le_refl _
  | cons a os ih =>
    have pos : 0 < a.layout.physical.align := Nat.pow_pos (by decide)
    rw [List.length_cons,objectCost,Radium.Heap.LayoutCost]
    omega

theorem Funds.stable (r : Room h n) : Funds .stable h n :=
  ⟨r,fun pos => False.elim ((Nat.lt_irrefl 0) pos)⟩

theorem Funds.room (f : Funds p h n) : Room h n := f.space.mono (Nat.le_add_right ..)

theorem Funds.mono (f : Funds p h n) (le : m ≤ n) (ok : p.covers q) : Funds q h m := by
  have ge := ok.units_le
  refine ⟨f.space.mono (by omega),?_⟩
  intro pos
  have := f.ids (by omega)
  omega

theorem Funds.change (f : Funds p h n) (shape : Shape t = Shape h) : Funds p t n :=
  ⟨f.space.restore (shape_active shape),fun pos => by rw [shape_length shape]; exact f.ids pos⟩

theorem Funds.enter {i : Image} {s : Values} {xs : Fields} {frame : Frame}
    (f : Funds p h n) (cap : i.cost ≤ n)
    (ok : p.covers (q.external (objectCost i.body.cfg.objects)))
    (entry : Entered i.body s h xs frame t) : Funds q t i.reserve := by
  have le := (ok.trans (q.external_covers _)).units_le
  unfold Image.cost at cap
  refine ⟨Room.after (f.space.mono (by omega)) entry.spent,?_⟩
  intro pos
  have enough := f.ids (by omega)
  have cost := ok.units_le
  rw [HeapEffect.external_cost _ _ pos] at cost
  have count := count_le i.body.cfg.objects
  rw [entry.count]
  omega

theorem Completed.of_eq (same : t.active = (h.close span).active)
    (ids : q.known → t.blocks.length ≤ h.blocks.length + q.count) :
    Completed q span h t := by
  have sub := Subactive.of_eq same
  exact ⟨fun _ => same,fun _ => sub,Nat.le_trans
    (high_mono (sub.trans (Subactive.closing _ _))) (Nat.le_add_right ..),ids⟩

theorem EffectBound.weaken {base : Heap} (e : EffectBound q h base t) (ok : p.covers q) :
    EffectBound p h base t := by
  have le := ok.units_le
  refine ⟨fun eq => e.stable (ok.stable eq),fun z => e.subset (by omega),
    Nat.le_trans e.growth (Nat.add_le_add_left le _),fun k => ?_⟩
  obtain ⟨known,count⟩ := ok.2 k
  exact Nat.le_trans (e.history known) (Nat.add_le_add_left count _)

theorem Completed.before (e : Completed q span t u) (shape : Shape t = Shape h) :
    Completed q span h u := by
  have same := shape_active shape
  have close := Heap.close_congr same span
  refine ⟨fun eq => (e.stable eq).trans close,
    fun z => (e.subset z).trans (.of_eq close),?_,?_⟩
  · rw [← active_high same]
    exact e.growth
  · rw [← shape_length shape]
    exact e.history

theorem Completed.exit {b : Body} {s : Values} {xs : Fields} {frame : Frame}
    (e : Completed q frame.span t u)
    (ok : p.covers (q.external (objectCost b.cfg.objects))) (entry : Entered b s h xs frame t) :
    EffectBound p h h u := by
  have bound := e.weaken (ok.trans (q.external_covers _))
  have small := fun z => (bound.subset z).trans (Subactive.of_eq entry.restore)
  have history : p.known → u.blocks.length ≤ h.blocks.length + p.count := by
    intro k
    obtain ⟨known,cap⟩ := ok.2 k
    obtain ⟨inside,eq⟩ := HeapEffect.external_history _ _ known
    have seen := e.history inside
    have count := count_le b.cfg.objects
    rw [entry.count] at seen
    omega
  refine ⟨fun eq => (bound.stable eq).trans entry.restore,small,?_,history⟩
  by_cases z : q.units = 0
  · exact Nat.le_trans (high_mono ((e.subset z).trans (Subactive.of_eq entry.restore)))
      (Nat.le_add_right ..)
  · have cost := ok.units_le
    rw [HeapEffect.external_cost _ _ (Nat.pos_of_ne_zero z)] at cost
    have room := entry.spent
    have peak := e.growth
    omega

theorem Funds.remaining (f : Funds p h n) (e : EffectBound p h h t) : Room t n :=
  Room.after (f.space.mono (by omega)) e.growth

theorem Funds.resume (f : Funds (p.sequence q) h n) (e : EffectBound p h h t)
    (can : p.permits q = true) : Funds q t n := by
  have room := f.space
  have ids := f.ids
  rw [HeapEffect.sequence_units] at room ids
  have lower := p.prefix_left q
  refine ⟨Room.after (room.mono (by omega)) e.growth,fun pos => ?_⟩
  have known : p.known := by
    simpa [HeapEffect.permits,Nat.ne_of_gt pos] using can
  have spent := e.history known
  specialize ids (by omega)
  rw [HeapEffect.prefixCost,ite_eq_right (Nat.ne_of_gt pos)] at ids
  omega

theorem Completed.call (e : Completed q span t u)
    (child : EffectBound p h h t) : Completed (p.sequence q) span h u := by
  have left := HeapEffect.sequence_left p q
  have right := HeapEffect.sequence_right p q
  refine ⟨?_,?_,?_,?_⟩
  · intro stable
    exact (e.stable (right.stable stable)).trans
      (Heap.close_congr (child.stable (left.stable stable)) _)
  · intro zero
    have := left.units_le
    have := right.units_le
    exact (e.subset (by omega)).trans ((child.subset (by omega)).close _)
  · rw [HeapEffect.sequence_units]
    have := p.prefix_left q
    have := child.growth
    have := e.growth
    omega
  · intro k
    obtain ⟨a,b,total⟩ := HeapEffect.sequence_history _ _ k
    have := e.history b
    have := child.history a
    omega

variable {x : HeapSlot} {bytes : Radium.Value}

theorem Funds.create (f : Funds (q.spend (Heap.LayoutCost x.layout)) h n)
    (made : x.Created h t bytes) :
    (x.id : Int) < Radium.Handle.radix ∧ Funds q t n := by
  have pos : 0 < x.layout.align := Nat.pow_pos (by decide)
  have r := f.space
  have ids := f.ids
  simp only [HeapEffect.spend_units,Heap.LayoutCost] at r ids
  specialize ids (by omega)
  refine ⟨?_,Room.after (r.mono ?_) made.fresh.room,fun _ => ?_⟩
  · rw [made.index]
    unfold Radium.Handle.radix
    omega
  · unfold Heap.LayoutCost; omega
  · rw [made.fresh.length]; omega

theorem Completed.create (e : Completed q span t u) (made : x.Created h t bytes) :
    Completed (q.spend (Heap.LayoutCost x.layout)) span h u := by
  have pos : 0 < x.layout.align := Nat.pow_pos (by decide)
  have room := made.fresh.room
  have grow := e.growth
  refine ⟨by simp [HeapEffect.spend],?_,?_,?_⟩
  · simp only [HeapEffect.spend_units,Heap.LayoutCost]
    intro z; omega
  · simp only [HeapEffect.spend_units]
    omega
  · intro k
    obtain ⟨known,eq⟩ := HeapEffect.spend_history _ _ k
    have := e.history known
    rw [made.fresh.length] at this
    rw [eq]
    unfold Heap.LayoutCost
    omega

theorem Funds.release (f : Funds (q.spend 0) h n) (gone : x.Freed h t) : Funds q t n := by
  have space := f.space
  have ids := f.ids
  simp only [HeapEffect.spend_units,Nat.zero_add] at space ids
  refine ⟨?_,fun pos => by rw [gone.length]; exact ids pos⟩
  unfold Room at *
  have := gone.high
  omega

theorem Completed.release (e : Completed q span t u) (gone : x.Freed h t) :
    Completed (q.spend 0) span h u := by
  have smaller : Subactive t h := by
    intro i info seen
    by_cases same : i = x.id
    · rw [same,gone.gone] at seen; contradiction
    · rwa [Heap.active,gone.others _ same] at seen
  refine ⟨by simp [HeapEffect.spend],?_,?_,?_⟩
  · simp only [HeapEffect.spend_units,Nat.zero_add]
    exact fun z => (e.subset z).trans (smaller.close _)
  · simp only [HeapEffect.spend_units,Nat.zero_add]
    exact Nat.le_trans e.growth (Nat.add_le_add_right gone.high _)
  · intro k
    obtain ⟨known,eq⟩ := HeapEffect.spend_history _ _ k
    rw [eq,Nat.zero_add,← gone.length]
    exact e.history known

end Svr.Logic.Spatial
