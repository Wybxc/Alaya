import Svr.Proof.Agreement
import Svr.Proof.Placement

/-! Two Rust proof functions differ in seven lists of mathematical
arguments, including calls under application congruence. -/
namespace DecisionBook
open Lean Alaya Svr.Proofs Svr.Proofs.Review
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

private def record {α : Type} [ToExpr α] (name : Name) (value : α) : MetaM Unit :=
  addDecl (.defnDecl {
    name, type := toTypeExpr α, value := toExpr value,
    levelParams := [], hints := .abbrev, safety := .safe})

private def inspect (text : String) (ns : Name) : MetaM Unit := do
  let input : Input := {basis := Standard.profile}
  let [p] := (← readBook text).programs | throwError "expected one filter proof"
  let .ok tree := plan input p | throwError "invalid filter plan"
  let r := Intent.registry input p
  let .ok ordered := Intent.align r p tree.jobs | throwError "invalid correspondence"
  unless ordered.length == 17 do throwError "missing steps"
  let _ ← explicitBook input text ns
  record (ns ++ `program) p
  record (ns ++ `registry) r
  record (ns ++ `goal) tree.claim
  record (ns ++ `jobs) (ordered.map Prod.snd)

run_meta inspect (include_str "proofs/decision/bound.json") `DecisionBook.Written
run_meta inspect (include_str "proofs/decision/inferred.json") `DecisionBook.Inferred

theorem accounts :
    Written.program.law = Inferred.program.law ∧
    Written.jobs.length = 17 ∧
    Accounted Standard.profile.env.base Written.registry Written.program Written.goal Written.jobs ∧
    Accounted Standard.profile.env.base Written.registry Inferred.program Written.goal Inferred.jobs :=
  ⟨rfl, rfl, Written.filter_length_le.accounted, Inferred.filter_length_le.accounted⟩

theorem different :
    (Written.jobs[4]?).bind Obligation.authored ≠
      (Inferred.jobs[4]?).bind Obligation.authored := by
  decide +kernel

theorem agreement : Agreement Standard.profile.env Written.jobs Inferred.jobs := by
  with_unfolding_all
    iterate 17 refine Agreement.cons rfl rfl rfl ?_
  exact Agreement.empty

theorem filter_length_le (A : Type) (keep : A → Bool) (xs : List A) :
    Nat.le (xs.filter keep).length xs.length :=
  Inferred.filter_length_le A keep xs

run_meta Svr.audit [``accounts, ``different, ``agreement, ``filter_length_le,
  ``Written.filter_length_le, ``Inferred.filter_length_le, ``Written.filter_length_le.accounted,
  ``Inferred.filter_length_le.accounted, ``Written.filter_length_le.complete,
  ``Inferred.filter_length_le.complete]
#print axioms agreement
#print axioms filter_length_le
end DecisionBook
