import CalculationBook
import Svr.Proof.Replacement

/-! Only the exclusion branch of a structural proof changes. In
particular, the two calculations for the empty list and the inclusion
case have independent proof obligations before this edit site. -/
namespace BranchBook
open Lean Alaya Svr.Proofs Svr.Proofs.Intent
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

private def saveData {α : Type} [ToExpr α] (name : Name) (v : α) : MetaM Unit :=
  addDecl (.defnDecl {
    name, type := toTypeExpr α, value := toExpr v,
    levelParams := [], hints := .abbrev, safety := .safe})

private def inspect (text : String) : MetaM (Program × Plan) := do
  let [p] := (← readBook text).programs | throwError "expected one function"
  let .ok tree := plan {basis := Standard.profile} p | throwError "invalid calculation"
  return (p,tree)

run_meta do
  let input : Input := {basis := Standard.profile}
  let text := include_str "proofs/calculations/branch.json"
  let (p,old) ← inspect (include_str "proofs/calculations/endpoints.json")
  let (q,new) ← inspect text
  let r := Intent.registry input p
  let .ok previous := Intent.align r p old.jobs | throwError "missing original obligations"
  unless (Intent.align r q old.jobs).toOption.isNone do throwError "accepted stale branch"
  -- The original name is already installed. Give exactly the old
  -- judgments temporary aliases so a duplicate name cannot reject
  -- the control before checking the correspondence itself.
  withoutModifyingEnv do
    let fresh := `BranchBook.Control
    let all := `judgment :: previous.map fun (i, _) =>
      Name.mkSimple s!"requirement{i}" ++ `judgment
    for suffix in all do
      let source := `CalculationBook.Endpoints.filter_length_le ++ suffix
      let info ← getConstInfo source
      addDecl (.thmDecl {
        name := fresh ++ suffix, type := info.type, levelParams := [], value := mkConst source})
    let .ok _ ← accountability input.basis.env.baseName r p old.claim previous fresh
      | throwError "the original correspondence failed"
    let .error reason ← accountability input.basis.env.baseName r q old.claim previous fresh
      | throwError "kernel accepted old obligations for the edited branch"
    unless reason.endsWith "(mismatched obligation)" do throwError "{reason}"
  let _ ← explicitBook input text `BranchBook.Edited
  saveData `BranchBook.original p
  saveData `BranchBook.updated q
  saveData `BranchBook.library (Intent.registry input p)
  saveData `BranchBook.newLibrary (Intent.registry input q)
  saveData `BranchBook.oldRoot old.claim
  saveData `BranchBook.oldJobs old.jobs.toList
  saveData `BranchBook.newJobs new.jobs.toList
  saveData `BranchBook.added (new.jobs.toList.drop 12)
  certifyCoverage input.basis.env.baseName ((new.jobs.toList.drop 12).map Obligation.claim)
    ((List.range 8).map fun i => `BranchBook.Edited.filter_length_le ++ .mkSimple s!"requirement{i+12}")
    `BranchBook.localJudgments

/-- Cons, recursive call, two mathematical lets, two established facts,
then the branch that dropped the head. -/
def path : List Location.Turn :=
  [.arm "Cons", .next, .next, .next, .next, .next, .arm "false"]

noncomputable def slot := (Location.find library original path).toOption.get (by with_unfolding_all rfl)
noncomputable def editedSlot := (Location.find library updated path).toOption.get (by with_unfolding_all rfl)
noncomputable def replacement := editedSlot.body
noncomputable def read := walk library slot.fuel slot.scope none

theorem same_interface :
    Location.install slot slot.body = original ∧ Location.install slot replacement = updated ∧
    library = newLibrary ∧ oldJobs.take 12 ++ added = newJobs ∧
    oldJobs.length = 18 ∧ newJobs.length = 20 ∧
    read replacement = .ok (added.map Requirement.ofJob) := by
  with_unfolding_all exact ⟨Location.recover slot, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem focused : Frame (schedule library) (Location.install slot) read := by
  with_unfolding_all exact Location.program slot rfl (fun _ => rfl)

theorem visible_and_hidden :
    slot.scope.facts.map Prod.fst = ["excluded", "total", "split", "ih"] ∧
    (Location.find library original [.arm "false"]).toOption = none ∧
    (Location.find library original [.arm "Cons", .arm "false"]).toOption = none ∧
    (Location.find library original [.arm "Cons", .next, .next, .next, .next, .next,
      .arm "Nil"]).toOption = none := by
  with_unfolding_all exact ⟨rfl, rfl, rfl, rfl⟩

theorem filter_length_le (A : Type) (keep : A → Bool) (xs : List A) :
    Nat.le (xs.filter keep).length xs.length :=
  Edited.filter_length_le A keep xs

abbrev Closed := ClosedLeaf Standard.profile.env

private theorem cons {o : Obligation} {os : List Obligation}
    (one : Closed o) (rest : ∀ x ∈ os, Closed x) :
    ∀ x ∈ o :: os, Closed x := by
  intro x mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact one
  exact rest x mem

theorem old_closed : ∀ o ∈ oldJobs, Closed o := by
  with_unfolding_all
    iterate 18 refine cons ⟨_, rfl, rfl⟩ ?_
  intro x mem
  contradiction

theorem added_closed : ∀ o ∈ added, Closed o := by
  with_unfolding_all
    iterate 8 refine cons ⟨_, rfl, rfl⟩ ?_
  intro x mem
  contradiction

/-- The six old tasks belonged to this branch. No task from the rest
of the proof is passed as a premise of the new local judgments. -/
theorem old_span :
    oldJobs = oldJobs.take 12 ++ oldJobs.drop 12 ++ [] ∧
    (oldJobs.map fun o => o.claim.name).Nodup ∧ oldJobs.drop 12 ≠ [] ∧
    read slot.body = .ok ((oldJobs.drop 12).map Requirement.ofJob) := by
  refine ⟨rfl, ?_, by intro h; contradiction, ?_⟩
  · decide +kernel
  · with_unfolding_all rfl

theorem recombine :
    Accounted Standard.profile.env.base library updated oldRoot newJobs ∧
    CheckedJobs Standard.profile.env.base Closed newJobs := by
  have prior : Accounted Standard.profile.env.base library
      (Location.install slot slot.body) oldRoot oldJobs := by
    rw [Location.recover]
    exact CalculationBook.Endpoints.filter_length_le.accounted
  have good : CheckedJobs Standard.profile.env.base Closed added := by
    intro o mem
    exact ⟨(covered_iff _ _).mp localJudgments _ (List.mem_map.mpr ⟨_,mem,rfl⟩), added_closed o mem⟩
  obtain ⟨parts, names, present, inspected⟩ := old_span
  obtain ⟨_, edit, _, changed, _, _, readNew⟩ := same_interface
  have h := Accounted.replace_segment (plug := slot.plug) (old := slot.body)
    (site := original.site) (d := original.law) (evidence := Closed) (new := replacement)
    prior old_closed focused parts names present inspected readNew good
  rw [List.append_nil, changed] at h
  rw [← edit]
  exact h

run_meta Svr.audit [``visible_and_hidden, ``same_interface, ``focused, ``old_span, ``old_closed, ``added_closed,
  ``recombine, ``filter_length_le, ``Edited.filter_length_le.accounted, ``Edited.filter_length_le.complete]
#print axioms same_interface
#print axioms recombine

end BranchBook
