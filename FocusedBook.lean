import EnvironmentBook
import Svr.Proof.Mixed

/-! Same substitution theorem, with five local requests. The variable
equation stays fixed. The first request is under the constant binder. -/
namespace FocusedBook
open Alaya Alaya.Proof Alaya.Evidence Alaya.Examples.Expressions Svr.Proofs
open EnvironmentBook (input left right)
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

run_meta do
  let text := include_str "proofs/focus/program.json"
  let receipt := include_str "proofs/focus/answers.json"
  let [p] := (← readBook text).programs | throwError "expected one proof"
  let .ok tree := plan input p | throwError "invalid proof"
  let .ok tasks := Refine.assignments input.basis.env tree | throwError "invalid requests"
  let requests := tasks.flatMap Refine.Work.requests
  unless tree.jobs.size == 13 && requests.length == 13 &&
      (requests.filter (·.2.isNone)).length == 5 do throwError "unexpected automation"
  let some first := tree.jobs[0]? | throwError "missing constant case"
  let some bridge := tree.jobs[2]? | throwError "missing variable equation"
  let .ok (.refine expression [hole]) := Refine.work input.basis.env first
    | throwError "expected one constant request"
  let _ ← fromWire input text receipt `FocusedBook.Checked
  let record {α : Type} [Lean.ToExpr α] (name : Lean.Name) (o : α) := Lean.addDecl (.defnDecl {
    name, type := Lean.toTypeExpr α, value := Lean.toExpr o, levelParams := [],
    hints := .abbrev, safety := .safe})
  record `FocusedBook.program p
  record `FocusedBook.bridge bridge
  record `FocusedBook.first first
  record `FocusedBook.expression expression
  record `FocusedBook.binding hole.binding
  record `FocusedBook.request hole.job

theorem eval_subst (e : Expr) (s : Nat → Expr) (env : Nat → Int) :
    (e.subst s).eval env = e.eval (fun i => (s i).eval env) :=
  Checked.eval_subst e s env

theorem same_row :
    program.law = EnvironmentBook.program.law ∧
    bridge.claim = {EnvironmentBook.bridge.claim with name := bridge.claim.name} ∧
    bridge.authored = EnvironmentBook.bridge.authored ∧
    Refine.work input.basis.env bridge =
      .ok (.fixed bridge (Beta.derivation (.con "Int") left right 4096)) := by
  with_unfolding_all exact ⟨rfl, rfl, rfl, rfl⟩

-- These records name kernel terms reified by the installer. There is
-- no executable constant for them in the native proof driver.
noncomputable def gap : Refine.Hole := ⟨binding, request⟩

theorem requested :
    Refine.work input.basis.env first = .ok (.refine expression [gap]) ∧
    request.claim.name = "induction::eval_subst/Const/next/post/hole0" ∧
    request.claim.context = first.claim.context ∧ request.claim.target = first.claim.target := by
  with_unfolding_all exact ⟨rfl, rfl, rfl, rfl⟩

noncomputable def AtRow (k : Nat) (job : Obligation) : Prop :=
  ((Intent.schedule (Intent.registry input program) program).toOption.bind
    fun items => items[k]?) = some (Intent.Requirement.ofJob job)

set_option maxHeartbeats 2200000 in
theorem positions : AtRow 0 first ∧ AtRow 2 bridge := by
  have h := Accounted.position (k := 0) (job := first) Checked.eval_subst.accounted rfl
  have k := Accounted.position (k := 2) (job := bridge) Checked.eval_subst.accounted rfl
  exact ⟨h, k⟩

open Alaya.Proof.Acceptance
variable {s : Session} {w w' : World} {out : Lean.Name} {tree : Plan}
    {action : Lean.MetaM (Rule × List Answer)} {result : Rule × List Answer}
    {submitted : List Answer}

theorem reviewed (ready : review input program (some submitted) out = .ok (tree, action))
    (ok : Runs s action w result w') :
    Beta.Judgment input.basis.env bridge.claim (.con "Int") left right := by
  obtain ⟨_, _, _, _, validated⟩ := Review.fixed_requirement ready ok (job := bridge)
    (k := 2) rfl positions.2 same_row.2.2.2
  exact Beta.validated validated

theorem checked_constant (ready : review input program (some submitted) out = .ok (tree, action))
    (ok : Runs s action w result w') :
    ∃ d name u v decl,
      Review.Supplied (Review.relevant program submitted) request.claim.name d ∧
      Runs s (validate input.basis.env request.claim d name) u (.ok decl) v ∧
      ∀ x ∈ d.steps.toList, ∀ id args, x.rule = .fact id args →
        id ∈ request.claim.allowed ∧ id ∈ first.claim.allowed := by
  have checked := (Review.mixed_source ready ok).requirement (job := first) (k := 0)
    rfl positions.1
  obtain ⟨d, name, u, v, decl, src, run, _, all⟩ :=
    Review.MixedJob.gap_verified checked requested.1 gap List.mem_cons_self
  refine ⟨d, name, u, v, decl, src, run, ?_⟩
  intro x mem id args fact
  obtain ⟨h, k, _⟩ := all x mem id args fact
  exact ⟨h, k⟩

run_meta Svr.audit [``same_row, ``requested, ``positions, ``reviewed, ``checked_constant,
  ``eval_subst, ``Checked.eval_subst.accounted, ``Checked.eval_subst.complete]
#print axioms same_row
#print axioms reviewed
#print axioms checked_constant
#print axioms eval_subst

end FocusedBook
