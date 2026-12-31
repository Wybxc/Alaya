import Svr.Spec.HeapEffect
import Svr.Logic.Typing.Entry
import Svr.Logic.Memory.Dynamic

/-! A public bound covers heap growth separately from the temporary
stack peak. Retiring a block may decrease the high address. The identity
counter includes retired blocks and is never recovered by freeing. -/
namespace Svr.Logic.Spatial
open Svr.Semantics Svr.Rust Svr.Spec Memory
open Svr.Semantics.Radium (Heap)

def Subactive (t h : Heap) :=
  ∀ i info, t.active i = some info → h.active i = some info

structure Funds (q : HeapEffect) (h : Heap) (reserve : Nat) : Prop where
  space : Room h (reserve + q.units)
  ids : 0 < q.units → h.blocks.length + q.units ≤ 2^64

/-- `base` is the heap obtained by closing the current frame or, for
an external observation, the heap at the call boundary. -/
structure EffectBound (q : HeapEffect) (h base t : Heap) : Prop where
  stable : q = .stable → t.active = base.active
  subset : q.units = 0 → Subactive t base
  growth : t.high ≤ h.high + q.units

abbrev Completed (q : HeapEffect) (first : Nat) (h t : Heap) :=
  EffectBound q h (h.close first) t

variable {p q : HeapEffect} {n m first : Nat} {h u t v : Heap}

theorem Subactive.close (ok : Subactive t h) (first : Nat) :
    Subactive (t.close first) (h.close first) := by
  intro i a seen
  rw [Heap.active_close] at *
  obtain ⟨same,cond⟩ := Option.filter_eq_some_iff.mp seen
  exact Option.filter_eq_some_iff.mpr ⟨ok _ _ same,cond⟩

theorem Subactive.trans (a : Subactive v t) (b : Subactive t h) : Subactive v h :=
  fun i z e => b i z (a i z e)

theorem Subactive.of_eq (same : t.active = h.active) : Subactive t h :=
  fun i z e => by rwa [← same]

theorem Subactive.closing (h : Heap) (k : Nat) : Subactive (h.close k) h := by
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

theorem Completed.of_eq (same : t.active = (h.close first).active) :
    Completed q first h t := by
  have sub := Subactive.of_eq same
  exact ⟨fun _ => same,fun _ => sub,Nat.le_trans
    (high_mono (sub.trans (Subactive.closing _ _))) (Nat.le_add_right ..)⟩

theorem EffectBound.weaken {base : Heap} (e : EffectBound q h base t) (ok : p.covers q) :
    EffectBound p h base t := by
  have le := ok.units_le
  exact ⟨fun eq => e.stable ((eq ▸ ok : HeapEffect.stable.covers q).stable),
    fun z => e.subset (by omega),Nat.le_trans e.growth (Nat.add_le_add_left le _)⟩

theorem Completed.before (e : Completed q first t u) (same : t.active = h.active) :
    Completed q first h u := by
  have close := Heap.close_congr same first
  refine ⟨fun eq => (e.stable eq).trans close,
    fun z => (e.subset z).trans (.of_eq close),?_⟩
  rw [← active_high same]
  exact e.growth

theorem Completed.exit {b : Body} {s : Values} {xs : Fields} {frame : Frame}
    (e : Completed q frame.first t u)
    (ok : p.covers (q.external (objectCost b.cfg.objects))) (entry : Entered b s h xs frame t) :
    EffectBound p h h u := by
  have bound := e.weaken (ok.trans (q.external_covers _))
  have small := fun z => (bound.subset z).trans (Subactive.of_eq entry.restore)
  refine ⟨fun eq => (bound.stable eq).trans entry.restore,small,?_⟩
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

theorem Funds.resume (f : Funds p h n) (e : EffectBound p h h t) (z : q.units = 0) :
    Funds q t n :=
  ⟨by rw [z,Nat.add_zero]; exact f.remaining e,fun pos => by omega⟩

theorem Completed.call (e : Completed q first t u) (z : q.units = 0)
    (child : EffectBound p h h t) : Completed (p.join q) first h u := by
  have left := HeapEffect.join_left p q
  have right := HeapEffect.join_right p q
  have sub := e.subset z
  refine ⟨?_,?_,?_⟩
  · intro stable
    exact (e.stable ((stable ▸ right : HeapEffect.stable.covers q).stable)).trans
      (Heap.close_congr (child.stable ((stable ▸ left : HeapEffect.stable.covers p).stable)) _)
  · intro zero
    have := left.units_le
    exact sub.trans ((child.subset (by omega)).close _)
  · have hi := high_mono (sub.trans (.closing _ _))
    exact Nat.le_trans hi (Nat.le_trans child.growth (Nat.add_le_add_left left.units_le _))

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

theorem Completed.create (e : Completed q first t u) (made : x.Created h t bytes) :
    Completed (q.spend (Heap.LayoutCost x.layout)) first h u := by
  have pos : 0 < x.layout.align := Nat.pow_pos (by decide)
  have room := made.fresh.room
  have grow := e.growth
  refine ⟨by simp [HeapEffect.spend],?_,?_⟩
  · simp only [HeapEffect.spend_units,Heap.LayoutCost]
    intro z; omega
  · simp only [HeapEffect.spend_units]
    omega

theorem Funds.release (f : Funds (q.spend 0) h n) (gone : x.Freed h t) : Funds q t n := by
  have space := f.space
  have ids := f.ids
  simp only [HeapEffect.spend_units,Nat.zero_add] at space ids
  refine ⟨?_,fun pos => by rw [gone.length]; exact ids pos⟩
  unfold Room at *
  have := gone.high
  omega

theorem Completed.release (e : Completed q first t u) (gone : x.Freed h t) :
    Completed (q.spend 0) first h u := by
  have smaller : Subactive t h := by
    intro i info seen
    by_cases same : i = x.id
    · rw [same,gone.gone] at seen; contradiction
    · rwa [Heap.active,gone.others _ same] at seen
  refine ⟨by simp [HeapEffect.spend],?_,?_⟩
  · simp only [HeapEffect.spend_units,Nat.zero_add]
    exact fun z => (e.subset z).trans (smaller.close _)
  · simp only [HeapEffect.spend_units,Nat.zero_add]
    exact Nat.le_trans e.growth (Nat.add_le_add_right gone.high _)

end Svr.Logic.Spatial
