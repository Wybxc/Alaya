import Svr.Logic.Program.World
import Svr.Spec.Correctness

/-! Rely-guarantee conditions on a pair of Noel threads. The choice of
a participant is arbitrary. Once selected, it takes a physical step. -/
namespace Svr.Logic.Spatial.Parallel
open Svr.Semantics.Boundary
open Svr.Spec (Correctness)
open Memory (Footprint Intact)

abbrev PhysicalHeap := Svr.Semantics.Radium.Heap

/-- The rank belongs to this thread. Other threads can run between
two reductions without spending its termination measure. -/
structure Thread where
  expr : Expr
  rank : Nat := 0

structure Invariant where
  holds : Thread → Thread → PhysicalHeap → Prop
  frame : Footprint := fun _ => False
  intact : ∀ {a b h}, holds a b h → Intact frame h := by
    intro a b h _ _ impossible
    contradiction

namespace Invariant
variable (I : Invariant)

def flip : Invariant where
  holds a b := I.holds b a
  frame := I.frame
  intact h := I.intact h

/-- The other participant can be at any point admitted by the
invariant. Even a diverging participant must make safe progress. -/
def Preserved (mode : Correctness) (post : Output → Prop) : Prop :=
  ∀ {a b h}, I.holds a b h → toVal a.expr = none →
    lang.Reducible a.expr h ∧ ∀ d t fs, Physical a.expr h d t fs →
      fs = [] ∧ ∃ rank, (mode = .total → rank < a.rank) ∧
        I.holds ⟨d,rank⟩ b t ∧ ∀ r, toVal d = some r → post r


/-- Noel stores countable existential families. A listing covers only
thread pairs which the invariant can actually admit. Neither the
expression language nor the space of predicates needs an encoding. -/
structure Listing (I : Invariant) where
  threads : Nat → Thread × Thread
  covers : ∀ {a b h}, I.holds a b h → ∃ n, threads n = (a,b)

def Listing.flip (L : Listing I) : Listing I.flip where
  threads n := (L.threads n).swap
  covers ok := by obtain ⟨n,e⟩ := L.covers ok; exact ⟨n,by rw [e]; rfl⟩

private structure Snapshot where
  left : Thread
  right : Thread
  heap : PhysicalHeap

private def Snapshot.flip (s : Snapshot) : Snapshot := ⟨s.right,s.left,s.heap⟩

/-- Each positive index is obtained from its parent by scheduling one
of the participants. The same node may occur more than once. -/
private def tree (root : Snapshot) (left right : Snapshot → Snapshot) : Nat → Snapshot
  | 0 => root
  | n+1 =>
    let s := tree root left right (n/2)
    if n % 2 = 0 then left s else right s

private theorem tree_left (s : Snapshot) (l r : Snapshot → Snapshot) (n : Nat) :
    tree s l r (2*n+1) = l (tree s l r n) := by
  rw [tree,show 2*n / 2 = n by omega]
  simp

private theorem tree_right (s : Snapshot) (l r : Snapshot → Snapshot) (n : Nat) :
    tree s l r (2*n+1+1) = r (tree s l r n) := by
  rw [tree,show (2*n+1) / 2 = n by omega]
  simp

private def Next (mode : Correctness) (post : Output → Prop) (s t : Snapshot) : Prop :=
  Physical s.left.expr s.heap t.left.expr t.heap [] ∧
  (mode = .total → t.left.rank < s.left.rank) ∧
  I.holds t.left s.right t.heap ∧ t.right = s.right ∧
  ∀ r, toVal t.left.expr = some r → post r

private noncomputable def choose (mode : Correctness) (post : Output → Prop) (s : Snapshot) :
    Snapshot := by
  classical
  exact if can : ∃ t, I.Next mode post s t then can.choose else s

private theorem chosen {I : Invariant} {mode : Correctness} {post : Output → Prop}
    {a b : Thread} {h : PhysicalHeap} (rule : I.Preserved mode post)
    (ok : I.holds a b h) (nv : toVal a.expr = none) :
    I.Next mode post ⟨a,b,h⟩ (I.choose mode post ⟨a,b,h⟩) := by
  obtain ⟨⟨d,t,fs,actual⟩,safe⟩ := rule ok nv
  obtain ⟨rfl,n,lt,valid,ret⟩ := safe d t fs actual
  have can : ∃ s, I.Next mode post ⟨a,b,h⟩ s :=
    ⟨⟨⟨d,n⟩,b,t⟩,actual,lt,valid,rfl,ret⟩
  rw [choose,dite_eq_left can]
  exact can.choose_spec

/-- Restrict an arbitrary physical invariant to a countable family by
following both choices at every finite schedule prefix. Determinism
for the selected thread ensures that this covers every reduction. -/
theorem schedules {I : Invariant} {mode : Correctness} {post other : Output → Prop}
    {a b : Thread} {h : PhysicalHeap}
    (left : I.Preserved mode post) (right : I.flip.Preserved mode other)
    (initial : I.holds a b h) :
    ∃ J : Invariant, Nonempty (Listing J) ∧ J.frame = I.frame ∧ J.holds a b h ∧
      J.Preserved mode post ∧ J.flip.Preserved mode other := by
  let root : Snapshot := ⟨a,b,h⟩
  let l := I.choose mode post
  let r := fun s : Snapshot => (I.flip.choose mode other s.flip).flip
  let table := tree root l r
  let J : Invariant := {
    frame := I.frame
    holds x y t := I.holds x y t ∧ ∃ n, table n = ⟨x,y,t⟩
    intact := fun ok => I.intact ok.1 }
  refine ⟨J,⟨⟨fun n => ((table n).left,(table n).right),?_⟩⟩,rfl,
    ⟨initial,0,by simp [table,tree,root]⟩,?_,?_⟩
  · rintro x y t ⟨_,n,eq⟩
    exact ⟨n,by rw [eq]⟩
  · rintro x y t ⟨ok,n,eq⟩ nv
    refine ⟨(left ok nv).1,?_⟩
    intro d u fs step
    obtain ⟨actual,lt,valid,same,ret⟩ := chosen left ok nv
    obtain ⟨rfl,rfl,rfl⟩ := actual.unique step
    refine ⟨rfl,_,lt,⟨valid,2*n+1,?_⟩,ret⟩
    change tree root l r _ = _
    rw [tree_left]
    rw [show tree root l r n = _ from eq]
    let s := l ⟨x,y,t⟩
    exact congrArg (fun z => Snapshot.mk s.left z s.heap) same
  · rintro y x t ⟨ok,n,eq⟩ nv
    refine ⟨(right ok nv).1,?_⟩
    intro d u fs step
    obtain ⟨actual,lt,valid,same,ret⟩ := chosen right ok nv
    obtain ⟨rfl,rfl,rfl⟩ := actual.unique step
    refine ⟨rfl,_,lt,⟨valid,2*n+1+1,?_⟩,ret⟩
    change tree root l r _ = _
    rw [tree_right]
    rw [show tree root l r n = _ from eq]
    let s := r ⟨x,y,t⟩
    exact congrArg (fun z => Snapshot.mk z s.right s.heap) same

end Invariant
end Svr.Logic.Spatial.Parallel
