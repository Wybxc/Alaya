import Svr.Logic.Program.Indexed

/-! Protect private locals across nested calls. A callee can change cells
in the caller's external heap. It cannot use one of the suspended stack
fields as such a cell, even if a forged view points into a live frame. -/
namespace Svr.Logic.Spatial
open Svr.Semantics Svr.Rust Memory Noel Ghost Jingle.Std

/-- Every current or suspended field remains inside the execution guard,
including uninitialized slots. A loan can appear in several guard frames
but it belongs only to the innermost active frame. -/
def PreservesFields (xs : Fields) (h t : Radium.Heap) : Prop :=
  ∀ x ∈ xs, ∀ {v}, At h x.region v → At t x.region v

variable {h t u : Radium.Heap} {f g limit : Frame} {xs ys : Fields}

theorem PreservesFields.of_keeps (k : Keeps h t ys) (apart : Memory.Disjoint ys xs) :
    PreservesFields xs h t :=
  fun x hx _ live => k live (fun y hy => apart y hy x hx)

theorem PreservesFields.trans (before : PreservesFields xs h t) (after : PreservesFields xs t u) :
    PreservesFields xs h u :=
  fun x hx _ live => after x hx (before x hx live)

theorem PreservesFields.subset (keep : PreservesFields xs h t) (sub : ys ⊆ xs) :
    PreservesFields ys h t := fun x hx => keep x (sub hx)

theorem PreservesFields.ready (keep : PreservesFields xs h t) (ok : Ready h xs) :
    Ready t xs := by
  refine ⟨fun x hx => ?_,ok.apart⟩
  obtain ⟨rep,v,live⟩ := ok.valid x hx
  exact ⟨rep,v,keep x hx live⟩

theorem PreservesFields.restore {b c s} (keep : PreservesFields f.fields h t)
    (ok : Holds b f h c s) : Holds b f t c s := by
  refine { ok with ready := keep.ready ok.ready, known := ?_ }
  intro i init
  obtain ⟨x,atX,read⟩ := ok.known.field init
  have mem := List.mem_of_getElem? atX
  obtain ⟨v,live⟩ := (ok.ready.valid x mem).2
  have load : x.load t = x.load h := by simp [Field.load,(keep x mem live).read,live.read]
  simp [Fields.load,atX,load,read]

/-- The guard is the intersection of all active frame restrictions. -/
def extendFrame (limit g : Frame) : Frame :=
  ⟨min limit.first g.first,g.fields ++ limit.fields,[]⟩

structure Suspended (f limit : Frame) (xs : Fields) (h : Radium.Heap) : Prop where
  below : limit.first ≤ f.first
  fields : f.fields ++ xs ⊆ limit.fields
  covered : limit.fields ⊆ f.fields ++ xs
  pending : Ready h xs
  apart : Memory.Disjoint f.fields xs
  older : ∀ x ∈ xs, Before f.first x.region

theorem Suspended.initial (f : Frame) (h : Radium.Heap) : Suspended f f [] h :=
  ⟨Nat.le_refl _,by simp,by simp,Ready.nil _,by simp [Memory.Disjoint],by simp⟩

theorem Suspended.advance (stack : Suspended f limit xs h) (keep : PreservesFields xs h t) :
    Suspended f limit xs t :=
  {stack with pending := keep.ready stack.pending}

theorem Suspended.pop (stack : Suspended f limit xs h) :
    PreservesFields xs h (h.close f.first) :=
  fun x hx _ live => live.close (stack.older x hx)

theorem Suspended.visible (stack : Suspended f limit xs h) : f.fields ⊆ limit.fields :=
  fun _ mem => stack.fields (List.mem_append_left _ mem)

theorem Suspended.saved (stack : Suspended f limit xs h) : xs ⊆ limit.fields :=
  fun _ mem => stack.fields (List.mem_append_right _ mem)

/-- Suspend the complement of the subobjects passed as loans. Other
bytes owned by a user predicate belong to neither private frame. -/
theorem Suspended.push {b s lent} (stack : Suspended f limit xs h)
    (ready : Ready h f.fields) (part : lent ⊆ f.fields) (entry : Entered b s h lent g t) :
    ∃ rest, Suspended g (extendFrame limit g) rest t ∧
      ∀ {u}, PreservesFields rest t u → KeepsOn h u f.fields lent ∧ PreservesFields xs h u := by
  classical
  let rest := (f.fields ++ xs).filter fun x => decide (∀ y ∈ lent, Apart y x)
  have member (x) : x ∈ rest ↔ x ∈ f.fields ++ xs ∧ (∀ y ∈ lent, Apart y x) := by
    simp only [rest,List.mem_filter,decide_eq_true_eq]
  have all : Ready h (f.fields ++ xs) := ready_append.mpr ⟨ready,stack.pending,stack.apart⟩
  have sub : rest ⊆ f.fields ++ xs := fun _ hx => ((member _).mp hx).1
  have ok : Ready h rest :=
    ⟨fun x hx => all.valid x (sub hx),all.apart.sublist (List.filter_sublist)⟩
  have older : ∀ x ∈ rest, Before g.first x.region := by
    intro x mem
    obtain ⟨_,live⟩ := (ok.valid x mem).2
    rw [entry.first]
    exact live.bound
  have cover : limit.fields ⊆ g.fields ++ rest := by
    intro x hx
    have old := stack.covered hx
    by_cases sent : x ∈ lent
    · exact List.mem_append_left _ (List.take_subset _ _ (entry.borrowed.symm ▸ sent))
    · refine List.mem_append_right _ ((member x).mpr ⟨old,?_⟩)
      intro y hy
      obtain ⟨i,atY⟩ := List.mem_iff_getElem?.mp (List.mem_append_left xs (part hy))
      obtain ⟨j,atX⟩ := List.mem_iff_getElem?.mp old
      exact all.indices (i := i) (j := j) (fun eq => sent ((Option.some.inj
        (atY.symm.trans (eq.symm ▸ atX))) ▸ hy)) atY atX
  refine ⟨rest,⟨Nat.min_le_right ..,?_,?_,Keeps.ready entry.saved (by simp [Memory.Disjoint]) ok,
    ?_,older⟩,?_⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (List.mem_append_left _)
      (fun mem => List.mem_append_right _ (stack.fields (sub mem)))
  · exact fun _ hx => (List.mem_append.mp hx).elim (List.mem_append_left _) (cover ·)
  · exact fun x hx y hy => entry.outside (older y hy) ((member y).mp hy).2 x hx
  · intro u keep
    have still : PreservesFields rest h u :=
      PreservesFields.trans (.of_keeps entry.saved (by simp [Memory.Disjoint])) keep
    constructor
    · intro x hx free live
      obtain ⟨repr,v,prior⟩ := live
      have after := still x ((member x).mpr ⟨List.mem_append_left _ hx,free⟩) prior
      exact ⟨⟨repr,v,after⟩,by simp [Field.load,after.read,prior.read]⟩
    · exact still.subset fun x hx => (member x).mpr
        ⟨List.mem_append_right _ hx, fun y hy => stack.apart y (part hy) x hx⟩

theorem Suspended.localChange (stack : Suspended f limit xs h)
    (kept : Keeps h t f.fields) (stable : t.active = h.active) :
    Changes ((Piece.auth h).join (executing h (outside limit h)))
      ((Piece.auth t).join (executing t (outside limit t))) :=
  Indexed.preserve stable fun _ free prior => kept.asset stable
    (free.2.smaller stack.visible) prior

theorem Suspended.closeChange (stack : Suspended f limit xs h) :
    Changes ((Piece.auth h).join (executing h (outside limit h)))
      ((Piece.auth (h.close f.first)).join (executing (h.close f.first) (outside limit (h.close f.first)))) := by
  refine Indexed.transition ?_
  intro a allowed ok
  exact ⟨(allowed.1.later stack.below).kept ok,allowed.1.close _,allowed.2⟩

private theorem combine {a : Asset} (outer : outside limit h a) (inner : outside g h a) :
    outside (extendFrame limit g) h a := by
  refine ⟨outer.1.both inner.1,?_⟩
  cases a with
  | allocation | bytes =>
    intro x mem
    exact (List.mem_append.mp mem).elim (inner.2 x) (outer.2 x)

private theorem enclosing {a : Asset} (outer : outside (extendFrame limit g) h a) :
    outside limit h a :=
  ⟨outer.1.later (Nat.min_le_left ..),outer.2.smaller (List.subset_append_right ..)⟩

theorem enterChange {b s lent} (limit : Frame) (sub : lent ⊆ limit.fields)
    (entry : Entered b s h lent g t) :
    Changes ((Piece.auth h).join (executing h (outside limit h)))
      ((Piece.auth t).join (executing t (outside (extendFrame limit g) t))) := by
  refine Indexed.transition ?_
  intro a outer live
  have frame : Framed (· = a) t g :=
    entry.protect (by rintro _ rfl; exact live)
      (by rintro _ rfl; exact outer.2.smaller sub)
  exact ⟨frame.intact a rfl,combine (limit := limit) (g := g) (h := t)
    ⟨outer.1.enter entry.restore,outer.2⟩ ⟨frame.survives a rfl,frame.free a rfl⟩⟩

theorem Suspended.resumeChange (stack : Suspended f limit xs h) (g : Frame)
    (kept : Keeps t u f.fields) (active : u.active = t.active) :
    Changes ((Piece.auth t).join (executing t (outside (extendFrame limit g) t)))
      ((Piece.auth u).join (executing u (outside limit u))) := by
  refine Indexed.transition ?_
  intro a frame live
  have outer := enclosing frame
  exact ⟨kept.asset active (outer.2.smaller stack.visible)
    live,outer.1.change active,outer.2⟩

end Svr.Logic.Spatial
