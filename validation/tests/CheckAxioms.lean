import Alaya.Language.Metatheory.Acceptance
import Validation
import ModelControls
import Polynomial
import ComposeBook
import BorrowExperiment

/-! Audit the installed implementation statements across the module boundaries.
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
    ``Svr.Model.valid_iff, ``Svr.Model.simplify_owned, ``Svr.Model.substitute_owned,
    ``Svr.Model.pair_iff, ``Svr.Model.exclusive_loan, ``Svr.Model.release_sound,
    ``Svr.Model.release_actual, ``Svr.Model.release_unique, ``Svr.Model.no_fixed_final,
    ``Svr.Model.Selection.first_meaning, ``Svr.Model.Selection.larger_meaning,
    ``Svr.Model.Selection.first_verified, ``Svr.Model.Selection.wrong_target,
    ``Svr.Model.Selection.combine_meaning, ``Svr.Model.Selection.ambiguous_dispatch,
    ``Svr.Model.Selection.wrong_instance, ``Svr.Model.Selection.wrong_trait, ``BorrowExperiment.owned_result,
    ``BorrowExperiment.first, ``BorrowExperiment.replace_in_block, ``BorrowExperiment.nested_frame]
  for (visitor, implementation) in [(``Svr.Model.simplify_owned, ``Svr.Owned.correct),
      (``Svr.Model.substitute_owned, ``Svr.Substitution.correct)] do
    Svr.DependencyAudit.check [visitor]
      [implementation, ``Svr.Model.interpreted, ``Svr.Model.representable, ``Svr.Model.selected] []
  Svr.DependencyAudit.check [``BorrowExperiment.owned_result]
    [``SafeProvider.verified, ``RawProvider.verified, ``Svr.Model.pair_iff, ``Svr.Model.selected,
     ``Svr.Model.Selection.larger_meaning, ``Alaya.Library.interpret] []
  Svr.DependencyAudit.check [``Svr.Compose.inline_and_simplify]
    [``Svr.Substitution.correct, ``Svr.Substitution.runs_iff, ``Svr.Substitution.linked,
     ``Svr.Substitution.Checked.eval_subst.judgment, ``Svr.Substitution.Checked.eval_with.judgment,
     ``Validation.Math.Expressions.substVar]
    []
  Svr.DependencyAudit.check [``Svr.Replay.polynomial_by_execution] [] [``Svr.Substitution.correct]
  for root in [``Svr.Replay.polynomial_by_execution, ``Svr.Compose.inline_and_simplify] do
    Svr.DependencyAudit.check [root]
      [``Svr.Owned.correct, ``Svr.Owned.Smart.value_sum, ``Svr.Owned.Smart.Checked.value_sum.judgment,
       ``Svr.Owned.Smart.drop_zero, ``Svr.Owned.Smart.keep_add]
      [``Validation.Math.Expressions.evalSmartAdd]
  Svr.DependencyAudit.check [``Svr.Replay.polynomial_by_rewrite] []
    [``Svr.Owned.correct, ``Svr.Owned.Smart.value_sum, ``Validation.Math.Expressions.evalSmartAdd]
  Alaya.Language.audit names
  logInfo "Checked the allowed axioms and implementation dependencies"
