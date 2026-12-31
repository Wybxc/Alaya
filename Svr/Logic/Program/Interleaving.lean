import Svr.Logic.Program.Pool
import Svr.Logic.Program.Concurrent
import Svr.Logic.Program.Adequacy

/-! Interleaving two computations in the Noel language. A thread has a
private token for its current expression. The shared invariant relates
both expressions and the physical heap. Each reduction must preserve
the other thread's token, including when either returns first. -/
namespace Svr.Logic.Spatial.Parallel
open Svr.Semantics.Boundary
open Noel Ghost Jingle.Std Connectives MaskedUpdate
open Svr.Spec (Correctness)
open Memory (Footprint Intact Piece)
open scoped Noel.Logic

variable [m : Model] {E : CoPset} {N : Namespace} {stage : Stage}
  {e : Expr} {P R : SpatialProp} {Q : Output → SpatialProp}

/-- Open a protected assertion for exactly one instruction. The
continuation can be a non-value. It can use the full mask only after
the shared assertion is restored. -/
theorem instruction (sub : nclose N ⊆ E) (nv : toVal e = none)
    (progress : ∀ h, world.state h ∗ₙ (P ∗ₙ R) ⊢ₙ Connectives.pure (lang.Reducible e h))
    (advance : ∀ h d t fs, Physical e h d t fs →
      world.state h ∗ₙ (P ∗ₙ R) ⊢ₙ BasicUpdate.upd (P ∗ₙ
        (world.state t ∗ₙ stage.residual ⟨E,d,Q⟩ ∗ₙ children world stage.residual fs))) :
    inv N P ∗ₙ R ⊢ₙ stage.check E e Q := by
  let F := E \ nclose N
  let close := P -∗ₙ shift F E emp
  refine Complete.trans ?_ Stage.roll
  simp only [stepWP,lang,nv]
  refine BI.forall_intro fun h => BI.wand_intro ?_
  refine Complete.trans (BI.sep_mono_left (BI.sep_mono_left (inv_open sub P))) ?_
  refine Complete.trans (BI.sep_mono_left frame_right) (Complete.trans frame_right ?_)
  have reord : (((P ∗ₙ close) ∗ₙ R) ∗ₙ world.state h) =
      ((world.state h ∗ₙ (P ∗ₙ R)) ∗ₙ close) := by ac_rfl
  refine Complete.trans (MaskedUpdate.mono (Complete.trans reord.to_bi.mp
    (BI.fupd_reserve (LawfulSet.empty_subset (s := F))))) ?_
  refine Complete.trans MaskedUpdate.trans (MaskedUpdate.mono ?_)
  refine BI.and_intro (Complete.trans Jingle.BI.sep_elim_right
    (Complete.trans Jingle.BI.sep_elim_left (progress h))) ?_
  refine BI.forall_intro fun d => BI.forall_intro fun t => BI.forall_intro fun fs =>
    BI.pure_imp_intro fun step => ?_
  refine Complete.trans frame_right (Complete.trans (MaskedUpdate.mono BI.emp_sep.mp) ?_)
  refine Complete.trans (MaskedUpdate.mono (Complete.trans (BI.sep_mono_left
    (advance h d t fs step)) (Complete.trans BasicUpdate.frame_right
      (basic_to_shift (E := F))))) (Complete.trans MaskedUpdate.trans ?_)
  let result := world.state t ∗ₙ stage.residual ⟨E,d,Q⟩ ∗ₙ children world stage.residual fs
  have back : ((P ∗ₙ result) ∗ₙ close) = ((close ∗ₙ P) ∗ₙ result) := by ac_rfl
  refine Complete.trans (MaskedUpdate.mono (Complete.trans back.to_bi.mp
    (Complete.trans (BI.sep_mono_left BI.wand_elim_left) frame_right))) ?_
  exact Complete.trans MaskedUpdate.trans (MaskedUpdate.mono BI.emp_sep.mp)

namespace Invariant
variable (I : Invariant)

def piece (a b : Thread) : Piece :=
  .single (.stack (I.holds a b) I.frame)

abbrev owns (a b : Thread) : SpatialProp :=
  Memory.owns resources (I.piece a b)

theorem change {a b c : Thread} {h t : PhysicalHeap} (ok : I.holds c b t) :
    world.state h ∗ₙ I.owns a b ⊢ₙ BasicUpdate.upd (world.state t ∗ₙ I.owns c b) := by
  refine Memory.update (Piece.update (Piece.valid_single.mpr ok)
    (Piece.single_allows.mpr trivial) ?_)
  intro claim compatible permitted _
  have allow := Piece.single_allows.mp permitted
  cases claim with
  | authority => contradiction
  | stack => contradiction
  | asset x => exact ⟨I.intact ok x allow, Piece.single_allows.mpr allow⟩

end Invariant

inductive ThreadRole
abbrev Token := Heap.Resource Unit Thread
abbrev model : Model := {
  signature := Signature.sum standardModel.signature (Signature.bank ThreadRole Token) }

variable [InG resources ThreadRole Token]

private abbrev Key := Ghost.Name ThreadRole
private abbrev cell (a : Thread) := (Heap.Map.empty (L := Unit)).set () (some a)
private abbrev record (k : Key) (a : Thread) : SpatialProp := Heap.interp k (cell a)
private abbrev ticket (k : Key) (a : Thread) : SpatialProp := Heap.pointsTo k () 1 a

private theorem fresh (a : Thread) :
    (emp : SpatialProp) ⊢ₙ BasicUpdate.upd (someOf fun k => record k a ∗ₙ ticket k a) := by
  let both := RA.op (Heap.authority (cell a)) (Heap.fragment () 1 a)
  have valid : RA.valid both := Heap.full_valid (by simp [cell])
  refine Complete.trans (own_alloc resources ThreadRole both valid) (BasicUpdate.mono ?_)
  refine BI.exists_elim fun k => BI.exists_intro_trans k ?_
  unfold record ticket Heap.interp Heap.pointsTo
  rw [own_op]

private theorem agree (k : Key) (a c : Thread) :
    record k a ∗ₙ ticket k c ⊢ₙ Connectives.pure (a = c) :=
  Complete.trans (Heap.lookup k (cell a) () 1 c) (BI.pure_mono fun eq => by simpa [cell] using eq)

private theorem replace (k : Key) (a c : Thread) :
    record k a ∗ₙ ticket k a ⊢ₙ BasicUpdate.upd (record k c ∗ₙ ticket k c) := by
  have lookup : (cell a).lookup () = some a := by simp [cell]
  simpa [record,ticket,cell] using Heap.store (s := resources) k lookup c

variable {I : Invariant} {L : I.Listing}

private abbrev packet (I : Invariant) (k l : Key) (a b : Thread) :=
  I.owns a b ∗ₙ record k a ∗ₙ record l b

private abbrev state (L : I.Listing) (k l : Key) : SpatialProp :=
  someOf fun n => packet I k l (L.threads n).1 (L.threads n).2

private theorem insert (L : I.Listing) (k l : Key) {a b h} (ok : I.holds a b h) :
    packet I k l a b ⊢ₙ state L k l := by
  obtain ⟨n,e⟩ := L.covers ok
  refine BI.exists_intro_trans n ?_
  rw [e]

private theorem mirror (L : I.Listing) (k l : Key) :
    state L k l ⊢ₙ state L.flip l k :=
  BI.exists_elim fun n => BI.exists_intro_trans n (BI.sep_mono_right BI.sep_symm)

private abbrev localState (N : Namespace) (P : SpatialProp) (k : Key) (a : Thread) :=
  inv N P ∗ₙ ticket k a

private abbrev opened (N : Namespace) (P : SpatialProp) (I : Invariant)
    (k l : Key) (h : PhysicalHeap) (a b : Thread) : SpatialProp :=
  ((world.state h ∗ₙ I.owns a b) ∗ₙ (record k a ∗ₙ ticket k a)) ∗ₙ
    (record l b ∗ₙ inv N P)

variable {k l : Key} {h t : PhysicalHeap} {a b c : Thread}

private theorem inspect (view : P ⊢ₙ state L k l)
    (use : ∀ b, I.holds a b h → opened N P I k l h a b ⊢ₙ R) :
    world.state h ∗ₙ (P ∗ₙ localState N P k a) ⊢ₙ R := by
  refine Complete.trans (BI.sep_mono_right (BI.sep_mono_left view)) ?_
  refine Complete.trans (BI.sep_mono_right BI.sep_exists_right.mp)
    (Complete.trans BI.sep_exists_left.mp (BI.exists_elim fun n => ?_))
  let x := (L.threads n).1
  let y := (L.threads n).2
  have order : (world.state h ∗ₙ ((I.owns x y ∗ₙ record k x ∗ₙ record l y) ∗ₙ
      localState N P k a)) =
      (((world.state h ∗ₙ I.owns x y) ∗ₙ (record k x ∗ₙ ticket k a)) ∗ₙ
        (record l y ∗ₙ inv N P)) := by unfold localState; ac_rfl
  refine Complete.trans order.to_bi.mp ?_
  refine BI.pure_elim (x = a) (Complete.trans Jingle.BI.sep_elim_left
    (Complete.trans Jingle.BI.sep_elim_right (agree k x a))) ?_
  intro same
  subst a
  refine BI.pure_elim (I.holds x y h) (Complete.trans Jingle.BI.sep_elim_left
    (Complete.trans Jingle.BI.sep_elim_left (Complete.trans (Memory.lookup h _)
      (BI.pure_mono Piece.valid_single.mp)))) (use y)

private theorem commit (pack : state L k l ⊢ₙ P) (ok : I.holds c b t) :
    opened N P I k l h a b ⊢ₙ
      BasicUpdate.upd (P ∗ₙ (world.state t ∗ₙ localState N P k c)) := by
  refine Complete.trans (BI.sep_mono_left (Complete.trans
    (BI.sep_mono (I.change ok) (replace k a c)) Jingle.bupd_sep)) ?_
  refine Complete.trans BasicUpdate.frame_right (BasicUpdate.mono ?_)
  have order : (((world.state t ∗ₙ I.owns c b) ∗ₙ (record k c ∗ₙ ticket k c)) ∗ₙ
      (record l b ∗ₙ inv N P)) =
      ((I.owns c b ∗ₙ record k c ∗ₙ record l b) ∗ₙ (world.state t ∗ₙ localState N P k c)) := by
    unfold localState
    ac_rfl
  exact Complete.trans order.to_bi.mp (BI.sep_mono_left (Complete.trans (insert L k l ok) pack))

variable {mode : Correctness} {post : Output → Prop}

private theorem advance (view : P ⊢ₙ state L k l) (pack : state L k l ⊢ₙ P)
    (rule : I.Preserved mode post) (accept : ∀ r, post r → emp ⊢ₙ Q r)
    (done : ∀ r, toVal a.expr = some r → post r)
    (later : ∀ c : Thread, (mode = .total → c.rank < a.rank) →
      (∀ r, toVal c.expr = some r → post r) →
      localState N P k c ⊢ₙ stage.residual ⟨⊤,c.expr,Q⟩) :
    localState N P k a ⊢ₙ stage.check ⊤ a.expr Q := by
  cases val : toVal a.expr with
  | some r =>
    have eq : a.expr = .value r := (lang.of_to val).symm
    rw [eq]
    exact Complete.trans BIAffine.drop (Complete.trans (accept r (done r val))
      (Complete.trans (twp_return world r) Stage.of_total))
  | none =>
    have dup : inv N P ⊢ₙ inv N P ∗ₙ inv N P := BI.intuitionistically_sep_idem.mpr
    refine Complete.trans (BI.sep_mono_left dup) (Complete.trans BI.sep_assoc.mp
      (instruction CoPset.subseteq_top val ?_ ?_))
    · intro h
      exact inspect view fun _ ok => BI.pure_intro (rule ok val).1
    · intro h d t fs physical
      refine inspect view fun b ok => ?_
      obtain ⟨rfl,rank,smaller,good,ret⟩ := (rule ok val).2 d t fs physical
      refine Complete.trans (commit pack good) (BasicUpdate.mono ?_)
      exact BI.sep_mono_right (BI.sep_mono_right (Complete.trans
        (later ⟨d,rank⟩ smaller ret) BI.sep_emp.mpr))

private theorem execute (view : P ⊢ₙ state L k l) (pack : state L k l ⊢ₙ P)
    (rule : I.Preserved mode post) (accept : ∀ r, post r → emp ⊢ₙ Q r)
    (done : ∀ r, toVal a.expr = some r → post r) :
    localState N P k a ⊢ₙ programWP mode ⊤ a.expr Q := by
  refine Stage.close ?_
  intro stage allowed
  cases stage with
  | total =>
    have total : mode = .total := allowed rfl
    induction eq : a.rank using Nat.strongRecOn generalizing a with
    | ind n ih =>
      refine advance view pack rule accept done fun c less ret => ?_
      exact ih c.rank (by rw [← eq]; exact less total) ret rfl
  | observe d =>
    clear allowed
    induction d generalizing a with
    | node f ih =>
      refine advance view pack rule accept done fun c _ ret => ?_
      exact BI.forall_intro fun j => ih j ret

def pair (a b : Thread) : Expr := .seq (.fork b.expr) (fun _ => a.expr)

private abbrev issued (L : I.Listing) (k l : Key) (a b : Thread) : SpatialProp :=
  state L k l ∗ₙ (ticket k a ∗ₙ ticket l b)

private theorem issue (L : I.Listing) (initial : I.holds a b h) :
    I.owns a b ⊢ₙ BasicUpdate.upd (someOf fun k => someOf fun l => issued L k l a b) := by
  have tickets := Complete.trans (BI.sep_mono (fresh a) (fresh b)) Jingle.bupd_sep
  refine Complete.trans BI.emp_sep.mpr (Complete.trans
    (BI.sep_mono_left (Complete.trans BI.sep_emp.mpr tickets))
    (Complete.trans BasicUpdate.frame_right (BasicUpdate.mono ?_)))
  refine Complete.trans (BI.sep_mono_left BI.sep_exists_right.mp)
    (Complete.trans BI.sep_exists_right.mp (BI.exists_elim fun k => BI.exists_intro_trans k ?_))
  refine Complete.trans (BI.sep_mono_left BI.sep_exists_left.mp)
    (Complete.trans BI.sep_exists_right.mp (BI.exists_elim fun l => BI.exists_intro_trans l ?_))
  have order : (((record k a ∗ₙ ticket k a) ∗ₙ (record l b ∗ₙ ticket l b)) ∗ₙ I.owns a b) =
      ((I.owns a b ∗ₙ record k a ∗ₙ record l b) ∗ₙ (ticket k a ∗ₙ ticket l b)) := by ac_rfl
  exact Complete.trans order.to_bi.mp (BI.sep_mono_left (insert L k l initial))

variable {other : Output → Prop}

/-- Combine two rely-guarantee proofs. A scheduler can run either
thread for any number of steps before the other one starts. -/
theorem run (N : Namespace) (L : I.Listing) (initial : I.holds a b h) (parent : I.Preserved mode post) (child : I.flip.Preserved mode other)
    (left : toVal a.expr = none) (right : toVal b.expr = none) :
    I.owns a b ⊢ₙ programWP mode ⊤ (pair a b) (fun r => Connectives.pure (post r)) := by
  refine Complete.trans (issue L initial) (Complete.trans (basic_to_shift (E := ⊤)) ?_)
  have absorb (e : Expr) (Q : Output → SpatialProp) :
      shift ⊤ ⊤ (programWP mode ⊤ e Q) ⊢ₙ programWP mode ⊤ e Q := by
    cases mode with
    | «partial» => exact fupd_wp world
    | total => exact fupd_twp world
  refine Complete.trans ?_ (absorb _ _)
  refine Complete.trans (MaskedUpdate.mono ?_) MaskedUpdate.trans
  refine BI.exists_elim fun k => BI.exists_elim fun l => ?_
  let P := state L k l
  refine Complete.trans (BI.sep_mono_left (inv_alloc ⊤ N P))
    (Complete.trans frame_right (MaskedUpdate.mono ?_))
  have dup : inv N P ⊢ₙ inv N P ∗ₙ inv N P := BI.intuitionistically_sep_idem.mpr
  have order : ((inv N P ∗ₙ inv N P) ∗ₙ (ticket k a ∗ₙ ticket l b)) =
      (localState N P l b ∗ₙ localState N P k a) := by unfold localState; ac_rfl
  refine Complete.trans (BI.sep_mono_left dup) (Complete.trans order.to_bi.mp ?_)
  unfold pair
  refine spawn ?_ ?_
  · exact execute (mirror L k l) (mirror L.flip l k) child
      (fun _ _ => Complete.refl) (by simp [right])
  · exact execute (L := L) Complete.refl Complete.refl parent
      (fun _ ok => BI.pure_intro ok) (by simp [left])

/-- Start a proof from the supplied physical state. Each independent
asset admitted by the invariant remains available to the environment.
The history index is local to this proof. -/
theorem fromHeap (N : Namespace) (parent : I.Preserved mode post)
    (child : I.flip.Preserved mode other) (left : toVal a.expr = none)
    (right : toVal b.expr = none) (initial : I.holds a b h) :
    Memory.owns resources (executing h I.frame) ⊢ₙ
      programWP mode ⊤ (pair a b) (fun r => Connectives.pure (post r)) := by
  obtain ⟨J,⟨listing⟩,same,init,leftRule,rightRule⟩ := Invariant.schedules parent child initial
  have change : Ghost.Changes (executing h I.frame) (J.piece a b) := by
    rintro rest ⟨u,valid⟩
    obtain ⟨pinned,good,separate⟩ := Piece.valid_join.mp valid
    have eq : u = h := Piece.valid_single.mp pinned
    subst u
    refine ⟨h, Piece.valid_join.mpr ⟨Piece.valid_single.mpr init,good,?_⟩⟩
    intro claim member
    have ok := Piece.single_allows.mp (separate _ member)
    apply Piece.single_allows.mpr
    cases claim with
    | authority => trivial
    | stack => contradiction
    | asset x => exact (same.symm ▸ (show I.frame x from ok) : J.frame x)
  refine Complete.trans (own_update Memory.heapName change) ?_
  refine Complete.trans (BasicUpdate.mono (run N listing init leftRule rightRule left right))
    (Complete.trans (basic_to_shift (E := ⊤)) ?_)
  cases mode with
  | «partial» => exact fupd_wp world
  | total => exact fupd_twp world

omit m [InG resources ThreadRole Token] in
theorem guarantee (parent : I.Preserved mode post) (child : I.flip.Preserved mode other)
    (left : toVal a.expr = none) (right : toVal b.expr = none) (initial : I.holds a b h) :
    Guarantee mode (pair a b) h post := by
  letI := model
  have v : Piece.Valid h (executing h I.frame) := Piece.valid_single.mpr rfl
  obtain ⟨r,hr⟩ := inhabit v (Piece.single_allows.mpr trivial)
  refine adequate ⟨r,?_⟩
  exact BI.sep_mono_right (BI.sep_mono_right
    (fromHeap nroot parent child left right initial)) _ hr

end Svr.Logic.Spatial.Parallel
