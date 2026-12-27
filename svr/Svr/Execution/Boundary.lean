import Alaya.Program
import Svr.Borrow.Link
import Svr.Runtime.Correct

/-! Project runtime theorems into proof programs. Runtime state and
observations enter the pure world only through a proved interface. -/
namespace Svr.Execution
open Alaya.Program
open Alaya.Examples.Expressions

def twice (e : Expr) : Block Expr :=
  invoke Owned.spec Owned.callable e fun a =>
  invoke Owned.spec Owned.callable a ret

theorem twice_checked : Checks Owned.spec twice := by
  intro e he
  unfold twice
  apply (wp_call _ _ _ _).mpr
  refine ⟨he, ?_⟩
  rintro a ⟨ha, ea⟩
  apply (wp_call _ _ _ _).mpr
  refine ⟨ha, ?_⟩
  rintro b ⟨hb, ab⟩
  exact ⟨hb, fun ρ => (ea ρ).trans (ab ρ)⟩

open Borrow Borrow.Authority
open scoped Noel.Logic

def increment (v : larger.Valid) (p : Pair) : Block Pair :=
  invoke larger v p fun r =>
    abbrevValue (r.entry + Client.code.increment) fun z =>
    establish (word z) (.choose (r.ends z) ret)

/-- The ghost choice ranges over final pairs admitted by the observation.
It never provides a second permission for the field. -/
theorem wp_increment (v : larger.Valid) (p : Pair) (K : Pair → Prop) :
    wp (increment v p) K ↔ Client.wp Client.code larger p K := by
  unfold increment Client.wp
  rw [wp_call]
  constructor
  · intro h
    refine ⟨h.1, fun r hr => ?_⟩
    have checked := h.2 r hr
    exact ⟨checked.1, checked.2 checked.1⟩
  · intro h
    exact ⟨h.1, fun r hr => ⟨(h.2 r hr).1, fun _ => (h.2 r hr).2⟩⟩

theorem increment_checked {run : Provider} (h : Provides run larger) :
    Checks increase (increment h.callable) :=
  fun p pre => (wp_increment _ _ _).mpr (Client.verified.2 p pre)

/-- Soundness for an arbitrary pure continuation and arbitrary spatial frame.
The transfer to a specific final pair requires a real successful write and return. -/
theorem transfer {run : Provider} (h : Provides run larger) (l : Layout) (k : Region)
    (p : Pair) (K : Pair → Prop) (checked : wp (increment h.callable p) K) (F : Spatial) :
    own (init k p) ∗ₙ F ⊢ₙ Authority.wp (init k p) (Client.execute Client.code run l k p)
      (fun s => post (fun t => t.phase = .sealed ∧ K t.mem) s ∗ₙ F) := by
  have call := (wp_increment _ _ _).mp checked
  apply Triple.frame
  apply (h l k p call.1).bind (Client.body Client.code k)
  rintro _ ⟨i, rfl, entry⟩
  obtain ⟨wordOK, _, cont⟩ := call.2 _ entry
  refine Triple.intro (t := finished k p i (get p i + 1)) ?_ rfl ⟨rfl, cont _ (realizes wordOK)⟩
  have read : readCurrent (loan k p i) (.field k 0) = .ok (get p i) := by
    simp [readCurrent, loan, init, Frames.top]
  have safe : word (get p i + ((1 : Nat) : Int)) := wordOK
  simp only [Client.body, read, Except.bind, Bind.bind, Client.code]
  rw [write_ok safe]
  exact finish_ok _

run_meta Alaya.Language.audit [``twice_checked, ``wp_increment, ``increment_checked, ``transfer]

end Svr.Execution
