import Svr.Logic.Program.Sharing
import Svr.Logic.Program.Funding

/-! Private frames during interleaving. The first field is the
shared cell, all remaining fields belong to this activation. The
addresses, initialized locals and stack budget survive interference. -/
namespace Svr.Logic.Spatial.Shared
open Svr.Semantics Memory
open Radium (Heap StackSpan Region)

variable {x : Cell} {h t : Heap} {f : Frame} {b : Body} {s : Values}
  {c : Control} {u : StackSpan} {v w : Int} {p q : Local x}

def Isolated (x : Cell) (f : Frame) :=
  ∃ locals, f.fields = x.field :: locals ∧ ∀ y ∈ locals, Inside f.span y.region

theorem isolated (e : Entered b s h [x.field] f t) :
    Isolated x f ∧ Fits f.span t := by
  obtain ⟨locals,eq,above⟩ := e.privateFields
  have len : t.blocks.length = f.span.first + f.span.count := by
    rw [e.width,show f.span.first = _ from e.first,e.count]
  refine ⟨⟨locals,eq,?_⟩,Nat.le_of_eq len.symm⟩
  intro y hy
  obtain ⟨i,ge,tag⟩ := above y hy
  obtain ⟨_,_,a⟩ := e.holds.ready.valid y (by rw [eq]; simp [hy])
  obtain ⟨j,lt,tag'⟩ := a.bound
  cases Radium.Provenance.alloc.inj (tag.symm.trans tag')
  exact ⟨i,by simp [StackSpan.contains,show f.span.first ≤ i from ge,← len,lt],tag⟩

def refresh (s : Values) (v : Int) : Values := ofFields (v :: s.data.drop 1)

@[simp] theorem get_refresh_zero (s : Values) (v : Int) : refresh s v 0 = v := rfl

@[simp] theorem get_refresh_succ (s : Values) (v : Int) (i : Nat) :
    refresh s v (i+1) = s (i+1) := by
  simp [refresh,ofFields,Values.get]

@[simp] theorem refresh_twice (s : Values) (v w : Int) :
    refresh (refresh s v) w = refresh s w := rfl

theorem Isolated.current (iso : Isolated x f) (hold : Holds b f h c s)
    (init : 0 ∈ c.storage.initialized) (inv : x.inv (s 0)) : x.Valid h (s 0) := by
  obtain ⟨locals,eq,_⟩ := iso
  have load := hold.known 0 init
  exact ⟨hold.ready.valid _ (by simp [eq]),by simpa [Fields.load,eq] using load,inv⟩

theorem Isolated.refresh (iso : Isolated x f) (hold : Holds b f h c s)
    (valid : x.Valid t w) (saved : Saved x f.span h t) :
    Holds b f t c (Shared.refresh s w) := by
  obtain ⟨locals,eq,inside⟩ := iso
  obtain ⟨_,prev,apart⟩ := ready_cons.mp (eq ▸ hold.ready : Ready h (x.field :: locals))
  have keep (y) (hy : y ∈ locals) :
      Memory.Available t y ∧ y.load t = y.load h := by
    obtain ⟨repr,data,a⟩ := prev.valid y hy
    have a' := saved (inside y hy) (apart y hy) a
    exact ⟨⟨repr,data,a'⟩,by simp [Field.load,a.read,a'.read]⟩
  refine ⟨hold.types,?_,?_,hold.old,hold.placed⟩
  · rw [eq]
    exact ready_cons.mpr ⟨valid.live,⟨fun y hy => (keep y hy).1,prev.apart⟩,apart⟩
  · rintro (_|i) mem
    · simp [Fields.load,eq,valid.load]
    · obtain ⟨y,idx,read⟩ := hold.known.field mem
      have hy : y ∈ locals := List.mem_of_getElem?
        (show locals[i]? = some y by simpa [eq] using idx)
      simp [Fields.load,idx,(keep y hy).2,read]

def active (iso : Isolated x f) (i : Image) (c : Control) (s : Values) (rank : Nat) :
    Local x where
  thread := ⟨.active (running i c f []),rank⟩
  span := f.span
  holds h v := Holds i.body f h c (refresh s v)
  stable prev valid saved := by simpa only [refresh_twice] using iso.refresh prev valid saved

theorem separate_empty : Separate ⟨0,0⟩ u := by simp [Separate,StackSpan.contains]
theorem fits_empty : Fits ⟨0,0⟩ h := by simp [Fits]

theorem Isolated.saved (iso : Isolated x f) (kept : Keeps h t f.fields)
    (sep : Separate f.span u) : Saved x u h t := by
  rintro r bytes ⟨i,hi,tag⟩ apart atH
  apply kept atH
  obtain ⟨locals,eq,inside⟩ := iso
  rw [eq]
  intro y hy
  rcases List.mem_cons.mp hy with rfl | member
  · exact apart
  · obtain ⟨j,hj,id⟩ := inside _ member
    left
    intro same
    cases Radium.Provenance.alloc.inj ((id.symm.trans same).trans tag)
    exact sep _ hj hi

theorem Respects.move (iso : Isolated x f) (fp : Fits f.span h)
    (kept : Keeps h t f.fields) (shape : Shape t = Shape h)
    (src : p.span = f.span) (dst : q.span = f.span) (same : q.need = p.need) :
    Respects p q h t := by
  refine ⟨by simpa [Fits,dst,shape_length shape] using fp,?_,?_⟩
  · rw [src,dst]
    exact fun u fit sep => ⟨by simpa [Fits,shape_length shape] using fit,sep,iso.saved kept sep⟩
  · simp [Room,shape_high shape,same]

theorem Respects.enter (e : Entered b s h [x.field] f t)
    (dst : q.span = f.span) (need : p.need = objectCost b.cfg.objects) (zero : q.need = 0) :
    Respects p q h t := by
  refine ⟨dst.symm ▸ (isolated e).2,?_,?_⟩
  · intro u fit _
    refine ⟨by unfold Fits at *; rw [e.count]; omega,?_,fun _ _ a => e.saved a (by simp)⟩
    rw [dst]
    intro i hi hu
    have first : f.span.first = h.blocks.length := e.first
    simp only [StackSpan.contains,Bool.and_eq_true,decide_eq_true_eq] at hi hu
    unfold Fits at fit
    omega
  · rw [need,zero]
    intro n r
    simpa using Room.after r e.spent

theorem Respects.retire (src : p.span = f.span) (dst : q.span = ⟨0,0⟩)
    (zero : q.need = 0) : Respects p q h (h.close f.span) := by
  refine ⟨dst.symm ▸ fits_empty,?_,?_⟩
  · rw [src,dst]
    intro u fit sep
    refine ⟨by simpa [Fits] using fit,separate_empty,?_⟩
    rintro r data ⟨i,hi,tag⟩ _ atH
    apply atH.close_outside
    intro j eq
    cases Radium.Provenance.alloc.inj (tag.symm.trans eq)
    exact Bool.eq_false_iff.mpr (fun yes => sep _ yes hi)
  · intro n r
    have le := high_mono (Subactive.closing h f.span)
    unfold Room at *
    omega

theorem Respects.idle (sp : q.span = p.span) (need : q.need = p.need)
    (fp : Fits p.span h) : Respects p q h h :=
  ⟨sp.symm ▸ fp,fun _ fit sep => ⟨fit,sp.symm ▸ sep,fun _ _ a => a⟩,by simp [need]⟩

end Svr.Logic.Spatial.Shared
