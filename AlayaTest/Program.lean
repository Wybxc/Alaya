import Alaya.Program
import Alaya.Examples.ProofExecution
import AlayaTest.Audit

namespace AlayaTest.Program
open Alaya.Program

-- The compatibility imports and the new interface share constructors,
-- proof terms and results. None of these examples needs a translation.
example (b : Alaya.Examples.Block A) (K : A → Prop) :
    Alaya.Examples.Block.obligations b False K = wp b K := rfl
example (b : Block A) (q : Alaya.Examples.Block.Outcome A) :
    Alaya.Examples.Block.Run b q = Block.Run b q := rfl
example (b : Block A) (K : A → Prop) (ok : wp b K) :
    Alaya.Examples.Block.Safe b False K := Alaya.Examples.Block.safe_of_obligations ok

-- Re-exporting a type does not automatically re-export its eliminators.
example : @Alaya.Examples.Plan.casesOn = @Plan.casesOn := rfl
example : @Alaya.Examples.Block.rec = @Block.rec := rfl
example : @Alaya.Examples.Block.Outcome.rec = @Block.Outcome.rec := rfl
example : @Alaya.Examples.Block.Run.rec = @Block.Run.rec := rfl

-- One mandatory sibling may itself be unprovable. Changing the
-- selected subtree can never erase the sibling from the package.
private def SideGoal (ok : Bool) := ok = true

private def withSibling (other : Bool) : Plan.Context SideGoal true true :=
  .under (inferInstanceAs (DecidableEq Bool))
    (fun i => if i then true else other) (fun _ => rfl)
    true .here (fun _ _ => .need _)

example (p : Plan SideGoal true) :
    ¬ ((withSibling false).plug p).Covered := by
  intro h
  have rest := ((Plan.Context.coverage _ _).mp h).2
  have missing := rest.2 false Bool.false_ne_true
  simp [Plan.Covered, SideGoal] at missing

example (p q : Plan SideGoal true) (old : ((withSibling true).plug p).Covered)
    (new : q.Covered) : ((withSibling true).plug q).Covered :=
  ((withSibling true).replace p q old new).1

-- No A, choice function, or decidability assumption is needed.
theorem abstractResult (A : Type) (r : A → Prop) (h : ∃ a, r a) :
    wp (conclude r) r := (conclude_post r).mpr h

theorem client (A : Type) (r s : A → Prop) (h : ∃ a, r a)
    (step : ∀ a, r a → s a) : wp (bindAt (conclude r) r ret) s :=
  (wp_bindAt ..).mpr ⟨abstractResult A r h, step⟩

example : ¬ wp (bindAt (establish False (ret ())) (fun _ => True)
    (fun _ => ret ())) (fun _ => True) := fun h => (mandatory _ _ h).1

example : ¬ wp (conclude (fun _ : Empty => True)) (fun _ => True) :=
  fun h => (conclude_post _).mp h |>.elim fun e _ => nomatch e

-- The generalized accumulator changes while the first coordinate
-- decreases. Only calls with a strictly smaller key are legal.
private def sum : Contract (Nat × Nat) Nat := ⟨fun _ => True, fun x r => r = x.1 + x.2⟩
private def measure (x : Nat × Nat) := x.1
private def step : ∀ x, (below sum Nat.lt measure (measure x)).Valid → Block Nat
  | (0, acc), _ => ret acc
  | (n+1, acc), ih => invoke _ ih (n, acc+1) ret

theorem changing_argument : sum.Valid := by
  apply recursive sum Nat.lt measure Nat.lt_wfRel.wf step
  rintro ⟨n,acc⟩ _ ih
  cases n with
  | zero => exact (Nat.zero_add acc).symm
  | succ n =>
    rw [step]
    apply (wp_rec ..).mpr
    refine ⟨⟨Nat.lt_succ_self n, trivial⟩, ?_⟩
    intro r h
    change r = n + (acc + 1) at h
    change r = n.succ + acc
    rw [h, Nat.succ_add, Nat.add_succ]

example (x) : ¬ (below sum Nat.lt measure (measure x)).pre x :=
  self_call_rejected sum Nat.lt measure Nat.lt_wfRel.wf x

run_meta AlayaTest.audit [
  ``Plan.Context.coverage, ``Plan.Context.replace,
  ``Plan.sound, ``Plan.sound_judgment, ``Block.reconstruct, ``Block.returns, ``Block.establishes,
  ``Block.total, ``Block.weakest, ``Block.safe_of_obligations, ``Block.obligations_of_safe,
  ``Contract.valid_of_total, ``Contract.call_sound, ``weakest, ``valid, ``wp_return, ``wp_let,
  ``wp_call, ``wp_establish, ``wp_local, ``wp_eliminate, ``wp_branch, ``cut, ``any_witness,
  ``reject_cherry_pick, ``no_ignored_assertion, ``missing_return, ``plug_obligations, ``wp_bind,
  ``bad_fallthrough, ``early_return, ``theorem_iff, ``conclude_wp, ``conclude_post, ``conclude_returns,
  ``conclude_fails, ``checks_iff, ``continuation_iff, ``insufficient_for_existence, ``insufficient_for_runtime,
  ``asFact, ``asExistential,
  ``fact_equivalence, ``existential_equivalence, ``wp_bindAt, ``wp_cut, ``mandatory, ``replace,
  ``replace_under, ``implementation, ``byExistence, ``wp_mono, ``Alaya.Program.inline, ``no_choice_leak,
  ``recursive, ``wp_rec, ``self_call_rejected, ``abstractResult, ``client, ``changing_argument]
#print axioms Plan.Context.replace
#print axioms replace_under
#print axioms byExistence
#print axioms insufficient_for_existence
#print axioms changing_argument

end AlayaTest.Program
