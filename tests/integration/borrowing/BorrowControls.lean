import BorrowExperiment
import BorrowTest.Borrow.Scope

namespace BorrowControls
open BorrowTest.Borrow BorrowTest.Resource BorrowTest.Borrow.Commands
open scoped Noel.Logic

private def k : Region := ⟨5,7⟩
private def γ := LifetimeLogic.Name.field k 0
private def δ := LifetimeLogic.Name.field k 1
private def s := loan k (3,9) .right

private def deep (outer : Name) : Effect Int :=
  scopedLoan outer fun inner =>
    (perform inner (.write 17)).bind fun _ => load inner

private def probe := scopedLoan γ deep

private def reports (v : Int) (t : State) :=
  v = 17 ∧ t.mem = (3,17) ∧ t.resolved 2 = some 17 ∧ t.resolved 1 = some 17

theorem nested : Effect.checks probe s reports := by
  simp only [probe, deep, checks_scope, Effect.checks_bind, checks_load, checks_perform]
  exact ⟨_, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem reactivated :
    ∃ v w, probe.run s = .ok (v,w) ∧ reports v w ∧ Tracks k (3,9) .right w ∧
      w.phase = .field .right .primary ∧ w.resolved 0 = none ∧
      ∀ u, Future w u → readFinal u δ = .ok (.scalar (get w.mem .right)) ∧
        ∀ a t, step u δ a ≠ .ok t :=
  restored (begins _ _ _ (by simp [valid, word])) rfl nested

theorem suspended (K : Int → State → Prop) :
    ¬ Effect.checks (scopedLoan γ (fun _ => load γ)) s K :=
  Effect.cannot_fail (f := .suspended) rfl

theorem skipped_child_return (K : Name → State → Prop) :
    ¬ Effect.checks (scopedLoan γ reborrow) s K :=
  Effect.cannot_fail (f := .suspended) rfl

theorem double_return (K : Unit → State → Prop) :
    ¬ Effect.checks (scopedLoan γ (fun inner => perform inner .release)) s K :=
  Effect.cannot_fail (f := .suspended) rfl

theorem leaked_name (K : Int → State → Prop) :
    ¬ Effect.checks ((scopedLoan γ Effect.pure).bind load) s K :=
  Effect.cannot_fail (f := .suspended) rfl

/-- A runtime success does not entitle the author to skip an assertion. -/
theorem erased_assertion :
    let test := (Effect.establish False).bind fun _ => probe
    test.run s = probe.run s ∧ ¬ Effect.checks test s reports :=
  ⟨rfl, fun h => ((Effect.checks_bind _ _ _ _).mp h).1⟩

theorem duplicate (r : Noel.Good Authority.Resource) :
    ¬ (Authority.own s ∗ₙ Authority.own s).holds r :=
  Effect.cannot_duplicate .now r

run_meta Alaya.Language.audit [``nested, ``reactivated, ``suspended, ``skipped_child_return,
  ``double_return, ``leaked_name, ``erased_assertion, ``duplicate]

open BorrowExperiment
open CompilerTest.Model.Selection (input)

-- Run the very same linked images on a tie. Fuel is used only by these
-- executable tests. All theorems above are independent of a test budget.
private def tie (raw : Bool) : Option Pair := do
  let .returned r := (increment raw).run 256 (input (4,4)) | none
  return (r 0, r 1)

private def nestedTie (raw : Bool) : Option (Int × Pair) := do
  let .returned r := (scopedClient raw).run 256 (fun | 0 | 1 => 4 | _ => 6) | none
  return (r 0, r 1, r 2)

#guard tie false == some (4,5) && tie true == some (5,4)
#guard nestedTie false == some (5,4,6) && nestedTie true == some (5,6,4)

end BorrowControls
