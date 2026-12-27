import Alaya.Language.Acceptance
import Svr
import ComposeBook
import BorrowExperiment

/-! Audit the installed implementation statements across the package boundary.
The shared language and example profiles have their own kernel audits. -/
open Lean

run_meta do
  let names := [
    ``Alaya.Language.Acceptance.function_complete,
    ``Alaya.Language.Rust.FunctionSource.relative_complete,
    ``Svr.Owned.Smart.value_sum, ``Svr.Owned.Smart.same_catalog,
    ``Svr.Owned.Smart.Checked.value_sum, ``Svr.Owned.Smart.Checked.value_sum.accounted,
    ``Svr.Owned.Smart.Checked.value_sum.complete,
    ``Svr.Owned.Smart.drop_zero, ``Svr.Owned.Smart.keep_add,
    ``Svr.Owned.Smart.permitted, ``Svr.Owned.Smart.no_shortcut,
    ``Svr.Owned.Smart.other_can_be_zero,
    ``Svr.Substitution.law_rule, ``Svr.Substitution.law_default, ``Svr.Substitution.no_shortcut,
    ``Svr.Substitution.Checked.eval_with, ``Svr.Substitution.Checked.eval_with.complete,
    ``Svr.Substitution.Checked.eval_with.accounted, ``Svr.Substitution.Checked.eval_subst,
    ``Svr.Substitution.Checked.eval_subst.complete, ``Svr.Substitution.Checked.eval_subst.accounted,
    ``Svr.Substitution.model_sound, ``Svr.Substitution.correct, ``Svr.Substitution.callable,
    ``Svr.Owned.law_rule, ``Svr.Owned.law_default,
    ``Svr.Owned.Checked.eval_simplify, ``Svr.Owned.Checked.eval_simplify.accounted,
    ``Svr.Owned.Checked.eval_simplify.complete, ``Svr.Owned.model_sound,
    ``Svr.Owned.correct, ``Svr.Replay.polynomial_by_execution, ``Svr.Compose.inline_and_simplify,
    ``BorrowExperiment.first, ``BorrowExperiment.replace_in_block, ``BorrowExperiment.nested_frame]
  Svr.DependencyAudit.check [``Svr.Compose.inline_and_simplify]
    [``Svr.Substitution.correct, ``Svr.Substitution.runs_iff, ``Svr.Substitution.linked,
     ``Svr.Substitution.Checked.eval_subst.judgment, ``Svr.Substitution.Checked.eval_with.judgment,
     ``Alaya.Examples.Expressions.substVar]
    []
  Svr.DependencyAudit.check [``Svr.Replay.polynomial_by_execution] [] [``Svr.Substitution.correct]
  for root in [``Svr.Replay.polynomial_by_execution, ``Svr.Compose.inline_and_simplify] do
    Svr.DependencyAudit.check [root]
      [``Svr.Owned.correct, ``Svr.Owned.Smart.value_sum, ``Svr.Owned.Smart.Checked.value_sum.judgment,
       ``Svr.Owned.Smart.drop_zero, ``Svr.Owned.Smart.keep_add]
      [``Alaya.Examples.Expressions.evalSmartAdd]
  Svr.DependencyAudit.check [``Svr.Replay.polynomial_by_rewrite] []
    [``Svr.Owned.correct, ``Svr.Owned.Smart.value_sum, ``Alaya.Examples.Expressions.evalSmartAdd]
  Alaya.Language.audit names
  for name in names do
    logInfo m!"{name}  {← collectAxioms name}"
