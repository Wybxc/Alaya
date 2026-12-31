import Svr.Logic.Program.Interleaving

/-! A local proof for a thread whose only shared state is an atomic
cell. Other threads may change the cell between any two steps. They
must respect the invariant and preserve all private stack bytes.
We reserve space for both stacks before the fork. -/
namespace Svr.Logic.Spatial.Shared
open Svr.Semantics Memory
open Svr.Semantics.Boundary (Expr Physical toVal)
open Svr.Spec (Correctness)
open Radium (Heap StackSpan Region)

structure Cell where
  field : Field
  inv : Int → Prop

structure Cell.Valid (x : Cell) (h : Heap) (v : Int) : Prop where
  live : Memory.Available h x.field
  load : x.field.load h = some v
  law : x.inv v

def Fits (s : StackSpan) (h : Heap) := s.first + s.count ≤ h.blocks.length

def Separate (s u : StackSpan) :=
  ∀ i, s.contains i = true → u.contains i = true → False

def Inside (s : StackSpan) (r : Region) :=
  ∃ i, s.contains i = true ∧ r.loc.provenance = .alloc i

def Saved (x : Cell) (s : StackSpan) (h t : Heap) :=
  ∀ {r v}, Inside s r → x.field.region.Apart r → At h r v → At t r v

/-- A local state must tolerate *any* new value that satisfies the
protocol. This excludes proofs that cache a load of shared memory in
the logical context and use it as the current value after a step. -/
structure Local (x : Cell) where
  thread : Parallel.Thread
  span : StackSpan := ⟨0,0⟩
  need : Nat := 0
  holds : Heap → Int → Prop := fun _ _ => True
  stable : ∀ {h t v w}, holds h v → x.Valid t w → Saved x span h t → holds t w := by
    intros; trivial

variable {x : Cell} {h t : Heap} {s u : StackSpan} {p q : Local x}
  {post other : Output → Prop} {mode : Correctness}

theorem Separate.symm (a : Separate s u) : Separate u s := fun i hi hj => a i hj hi

structure Respects (p q : Local x) (h t : Heap) : Prop where
  fits : Fits q.span t
  frame : ∀ u, Fits u h → Separate p.span u →
    Fits u t ∧ Separate q.span u ∧ Saved x u h t
  budget : ∀ n, Room h (p.need + n) → Room t (q.need + n)

/-- One justified instruction. A diverging service may revisit the
same local state, whereas a total proof must decrease its rank. -/
structure Next (mode : Correctness) (post : Output → Prop) (R : Local x → Prop)
    (p : Local x) : Prop where
  done : ∀ r, toVal p.thread.expr = some r → post r
  step : toVal p.thread.expr = none →
    ∀ {h v}, x.Valid h v → p.holds h v → Fits p.span h → Room h p.need →
      ∃ q t w, Physical p.thread.expr h q.thread.expr t [] ∧ x.Valid t w ∧
        q.holds t w ∧ Respects p q h t ∧
        (mode = .total → q.thread.rank < p.thread.rank) ∧ R q

def Safe (mode : Correctness) (post : Output → Prop) (p : Local x) :=
  ∃ R : Local x → Prop, R p ∧ ∀ q, R q → Next mode post R q

theorem Next.mono {R S : Local x → Prop} (d : Next mode post R p)
    (sub : ∀ q, R q → S q) : Next mode post S p := by
  refine ⟨d.done,?_⟩
  intro nv h v a b c f
  obtain ⟨q,t,w,k,valid,held,frame,less,r⟩ := d.step nv a b c f
  exact ⟨q,t,w,k,valid,held,frame,less,sub _ r⟩

theorem Safe.unfold (ok : Safe mode post p) : Next mode post (Safe mode post) p := by
  obtain ⟨R,r,closed⟩ := ok
  exact (closed p r).mono fun _ h => ⟨R,h,closed⟩

theorem Safe.intro (d : Next mode post (Safe mode post) p) : Safe mode post p := by
  refine ⟨fun q => q = p ∨ Safe mode post q,.inl rfl,?_⟩
  rintro q (rfl|ok)
  · exact d.mono fun _ => Or.inr
  · exact ok.unfold.mono fun _ => Or.inr

private def joint (x : Cell) (mode : Correctness) (post other : Output → Prop) :
    Parallel.Invariant where
  holds a b h := ∃ p q : Local x, ∃ v,
    p.thread = a ∧ q.thread = b ∧ Safe mode post p ∧ Safe mode other q ∧
    x.Valid h v ∧ p.holds h v ∧ q.holds h v ∧ Fits p.span h ∧ Fits q.span h ∧
    Separate p.span q.span ∧ Room h (p.need + q.need)

private theorem swap {a b : Parallel.Thread} (j : (joint x mode post other).holds a b h) :
    (joint x mode other post).holds b a h := by
  obtain ⟨p,q,v,rfl,rfl,l,r,valid,hp,hq,fp,fq,sep,room⟩ := j
  exact ⟨q,p,v,rfl,rfl,r,l,valid,hq,hp,fq,fp,sep.symm,Nat.add_comm p.need q.need ▸ room⟩

private theorem preserved : (joint x mode post other).Preserved mode post := by
  rintro a b h ⟨p,q,v,rfl,rfl,l,r,valid,hp,hq,fp,fq,sep,room⟩ nv
  obtain ⟨u,t,w,step,vw,held,respect,less,next⟩ :=
    l.unfold.step nv valid hp fp (room.mono (Nat.le_add_right _ _))
  obtain ⟨fresh,apart,saved⟩ := respect.frame _ fq sep
  refine ⟨⟨_,_,_,step⟩,?_⟩
  intro d t' fs actual
  obtain ⟨rfl,rfl,rfl⟩ := step.unique actual
  exact ⟨rfl,u.thread.rank,less,
    ⟨u,q,w,rfl,rfl,next,r,vw,held,q.stable hq vw saved,respect.fits,fresh,
     apart,respect.budget _ room⟩,next.unfold.done⟩

private theorem flipped : (joint x mode post other).flip.Preserved mode other := by
  intro a b h j nv
  obtain ⟨live,run⟩ := preserved (swap j) nv
  refine ⟨live,?_⟩
  intro d t fs step
  obtain ⟨rfl,n,less,hold,done⟩ := run d t fs step
  exact ⟨rfl,n,less,swap hold,done⟩

/-- Arbitrary schedules, including preemption at every physical step.
A caller proves each thread once, independently of the other code. -/
theorem guarantee {v : Int} (left : Safe mode post p) (right : Safe mode other q)
    (a : toVal p.thread.expr = none) (b : toVal q.thread.expr = none)
    (initial : x.Valid h v) (hp : p.holds h v) (hq : q.holds h v)
    (fp : Fits p.span h) (fq : Fits q.span h) (sep : Separate p.span q.span)
    (room : Room h (p.need + q.need)) :
    Guarantee mode (Parallel.pair p.thread q.thread) h post :=
  Parallel.guarantee (I := joint x mode post other) preserved flipped a b
    ⟨p,q,v,rfl,rfl,left,right,initial,hp,hq,fp,fq,sep,room⟩

end Svr.Logic.Spatial.Shared
