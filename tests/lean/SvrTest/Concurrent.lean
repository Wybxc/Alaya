import Svr.Logic.Program.Concurrent
import Svr.Logic.Program.Adequacy

/-! Two threads increment one even counter. Both threads share the same
invariant. A real byte cannot exceed 255, so the proof includes wraparound
and does not assume that the child runs before the parent exits. -/
namespace SvrTest.Concurrent
open Svr.Semantics Svr.Logic.Spatial Svr.Semantics.Boundary
open Svr.Logic.Memory (Piece Room Available)
open Svr.Rust Noel Jingle.Std Connectives
open scoped Noel.Logic

private def byte := ScalarType.mk ⟨1,1⟩ false .integer
private def cell (p : Radium.Loc) := Field.mk p byte
private def inc (p : Radium.Loc) : Expr := .rmw .add (cell p) 2
private def pair (p : Radium.Loc) : Expr := .seq (.fork (inc p)) (fun _ => inc p)
private def even (z : Int) := 0 ≤ z ∧ z < 256 ∧ z % 2 = 0
private def view (i : Nat) : Int := 2 * (i % 128 : Nat)
private def ns : Namespace := nroot.@(6 : Nat)

private theorem step (i : Nat) :
    view (i+1) = Rmw.add.next byte (view i) 2 := by
  change view (i+1) = (view i + 2) % 256
  unfold view
  omega

variable [m : Model]

private abbrev protocol : CellProtocol := { value := view, extra := fun _ => emp }

private theorem increment (p : Radium.Loc) :
    protocol.shared ns (cell p) 0 ⊢ₙ
      twp world ⊤ (inc p) (fun r => Connectives.pure (even (r.observation 0))) := by
  refine Complete.trans BI.sep_emp.mpr (CellProtocol.update CoPset.subseteq_top .add 2
    (show Rmw.Supported byte by decide)
    (show byte.lo ≤ 2 ∧ 2 ≤ byte.hi by decide)
    (fun i => i+1) (post := fun z => Connectives.pure (even z)) step ?_)
  intro i
  refine BI.sep_mono_right (BI.pure_intro ?_)
  change even (view i)
  unfold even view
  omega

private theorem share (p : Radium.Loc) :
    Svr.Logic.Memory.owns resources (.bundle (Room · 0) [cell p] [0]) ⊢ₙ
      twp world ⊤ (pair p) (fun r => Connectives.pure (even (r.observation 0))) := by
  rw [← singleField]
  refine Complete.trans BI.sep_emp.mpr (CellProtocol.start (mode := .total)
    (c := protocol) (N := ns) (n := 0) (x := cell p) 0 ?_)
  refine CellProtocol.parallel ?_ (increment p)
  exact Complete.trans (increment p) (mono fun _ => BIAffine.drop)

omit m in
theorem concurrent (p : Radium.Loc) (h : Radium.Heap)
    (room : Room h 0) (ready : Available h (cell p)) (initial : (cell p).load h = some 0) :
    lang.Total (pair p) h (fun r => even (r.observation 0)) := by
  letI := standardModel
  have good : Piece.Valid h (.bundle (Room · 0) [cell p] [0]) :=
    Piece.valid_bundle.mpr ⟨room,Svr.Logic.Memory.ready_cons.mpr
      ⟨ready,Svr.Logic.Memory.Ready.nil _,by simp⟩,by simp [loadFields,initial]⟩
  obtain ⟨r,hr⟩ := inhabit good Piece.client
  refine adequate (mode := .total) ⟨r,?_⟩
  exact BI.sep_mono_right (BI.sep_mono_right (share p)) _ hr

-- Frame a second byte and read both old values. The operation is
-- sequentially consistent even when the first increment wraps.
private def twoSteps (z : Int) : Option (Int × Int × Int × Int) := do
  let u8 := RustType.int ⟨1,1⟩ .u8
  let ([p,q],h) ← reserveObjects .empty [u8,u8] | none
  let h ← storeFields h [p,q] [z,37]
  let (a,h) ← Rmw.add.run p 2 h
  let (b,h) ← Rmw.add.run p 2 h
  return (a,b,← p.load h,← q.load h)

#guard twoSteps 0 == some (0,2,4,37)
#guard twoSteps 254 == some (254,0,2,37)
#guard twoSteps 256 == none

private def rejected : Option Bool := do
  let ([p],h) ← reserveObjects .empty [.int ⟨1,1⟩ .u8] | none
  guard (Rmw.swap.run p 0 h).isNone
  let h ← p.store h 0
  guard (Rmw.add.run p 256 h).isNone
  guard (Rmw.sub.run p (-1) h).isNone
  let (a,h) ← Rmw.sub.run p 1 h
  let (b,h) ← Rmw.swap.run p 3 h
  return a == 0 && b == 255 && p.load h == some 3

#guard rejected == some true

run_meta Alaya.Language.audit [``concurrent]

end SvrTest.Concurrent
