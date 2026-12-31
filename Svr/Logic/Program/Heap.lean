import Svr.Logic.Program.Suspension
import Svr.Logic.Program.Dynamic
import Svr.Logic.Places.Box

/-! The allocation ticket and the typed bytes are available outside the
private frame. Allocation followed by a local store is one machine step.
Its two frame-preserving updates compose under the very same frame. -/
namespace Svr.Logic.Spatial
open Svr.Semantics Svr.Rust Memory Noel Ghost Jingle.Std
open scoped Noel.Logic

namespace HeapStep
variable {h t u : Radium.Heap} {x : HeapSlot} {v : Radium.Value}
  {P : Radium.Value → Prop} {f limit : Frame} {xs : Fields}

def scalar (ty : ScalarType) (z : Int) (bytes : Radium.Value) :=
  ty.Representable ∧ ty.decode bytes = some z

def claim (limit : Frame) (h : Radium.Heap) (x : HeapSlot) (P : Radium.Value → Prop) :=
  (executing h (outside limit h)).join (x.piece P)

private theorem unchanged {a b c : Piece} (step : Changes a b) : Changes (a.join c) (b.join c) := by
  intro d good
  change ∃ h, Piece.Valid h ((a.join c).join d) at good
  change ∃ h, Piece.Valid h ((b.join c).join d)
  rw [Piece.join_assoc] at good ⊢
  exact step (c.join d) good

private theorem admit (made : x.Created h t v) (stack : Suspended f limit xs h)
    (ready : Ready h f.fields) (P : Radium.Value → Prop) :
    outside limit t x.ticket ∧ outside limit t (x.data P) := by
  have all : Ready h (f.fields ++ xs) := ready_append.mpr ⟨ready,stack.pending,stack.apart⟩
  have dis (a) (mem : a ∈ limit.fields) : a.region.loc.provenance ≠ .alloc x.id := by
    obtain ⟨_,live⟩ := (all.valid a (stack.covered mem)).2
    obtain ⟨i,lt,eq⟩ := live.bound
    rw [eq,made.index]
    simp; omega
  exact ⟨⟨.inr ⟨_,_,_,rfl,made.owned.ticket⟩,fun a m _ => dis a m⟩,
    ⟨.inr ⟨_,_,_,rfl,made.owned.ticket⟩,fun a m => Or.inl (dis a m)⟩⟩

theorem create (made : x.Created h t v) (accept : P v)
    (stack : Suspended f limit xs h) (ready : Ready h f.fields)
    (kept : Keeps t u f.fields) (active : u.active = t.active) :
    Changes ((Piece.auth h).join (executing h (outside limit h)))
      ((Piece.auth u).join (claim limit u x P)) := by
  have stack' := stack.advance (t := t) (fun _ _ _ live => made.fresh.frame live)
  have localWrite := unchanged (c := x.piece P) (stack'.localChange kept active)
  rw [Piece.join_assoc,Piece.join_assoc (Piece.auth u)] at localWrite
  intro d good
  apply localWrite d
  refine createChange (pre := (· = h)) (F := outside limit h) (post := (· = t))
    made accept rfl (admit made stack ready P) ?_ d good
  intro a old _
  refine ⟨old.1.transfer ?_,old.2⟩
  intro i b sz act
  obtain ⟨_,lookup,_⟩ := Option.bind_eq_some_iff.mp act
  rwa [Radium.Heap.active,made.fresh.earlier i (List.getElem?_eq_some_iff.mp lookup).choose]

variable [m : Model]

theorem group (limit : Frame) (h : Radium.Heap) (gs : Accounts) (x : HeapSlot)
    (P : Radium.Value → Prop) (R : SpatialProp) :
    (owns (outside limit h) h gs ∗ₙ Memory.owns resources (x.piece P) ∗ₙ R) =
    ((Memory.owns resources (claim limit h x P) ∗ₙ ownedAccounts resources gs) ∗ₙ R) := by
  rw [owns,claim,← Memory.owns_join,← BI.sep_assoc.to_eq]
  exact congrArg (fun q : SpatialProp => q ∗ₙ R) BI.sep_right_comm.to_eq

def Owned (limit : Frame) (h : Radium.Heap) (x : HeapSlot) (P : Radium.Value → Prop) :=
  (∃ v, x.Owns h v ∧ P v) ∧ Outside limit.fields x.ticket ∧ Outside limit.fields (x.data P)

theorem inspect (limit : Frame) (h : Radium.Heap) (x : HeapSlot) (P : Radium.Value → Prop) :
    Memory.owns resources (claim limit h x P) ⊢ₙ Connectives.pure (Owned limit h x P) := by
  refine Complete.trans (own_valid _ _) (BI.pure_mono ?_)
  rintro ⟨t,ok⟩
  obtain ⟨pin,live,free⟩ := Piece.valid_join.mp ok
  obtain rfl : t = h := Piece.valid_single.mp pin
  rw [executing,HeapSlot.piece,Piece.disjoint_join,Piece.disjoint_single,Piece.disjoint_single,
    Piece.single_allows,Piece.single_allows] at free
  exact ⟨HeapSlot.valid.mp live,free.1.2,free.2.2⟩

omit m in
theorem Owned.keeps (own : Owned limit h x P) (done : x.Freed h t) :
    PreservesFields limit.fields h t := by
  obtain ⟨⟨_,o,_⟩,ticket,bytes⟩ := own
  exact fun a mem _ old => done.keeps old
    (o.disjoint old (ticket a mem) (Radium.Region.Apart.symm (bytes a mem)))

omit m in
theorem release (own : Owned limit h x P) (done : x.Freed h t) :
    Changes ((Piece.auth h).join (claim limit h x P))
      ((Piece.auth t).join (executing t (outside limit t))) := by
  obtain ⟨⟨_,o,_⟩,_⟩ := own
  refine releaseChange done o rfl ?_
  intro a prior sep live
  obtain ⟨ticket,bytes⟩ := HeapSlot.allows.mp sep
  refine ⟨?_,prior.2⟩
  rcases prior.1 with old | ⟨i,addr,size,eq,active⟩
  · exact .inl old
  have ne : i ≠ x.id := by
    cases a with
    | allocation =>
      cases Radium.Provenance.alloc.inj eq
      exact Ne.symm ticket
    | bytes =>
      obtain ⟨_,old,_⟩ := live
      exact fun same => o.disjoint old ticket bytes (same ▸ eq)
  refine .inr ⟨i,addr,size,eq,?_⟩
  rwa [Radium.Heap.active,done.others i ne]

end HeapStep
end Svr.Logic.Spatial
