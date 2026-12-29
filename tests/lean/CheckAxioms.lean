import Alaya.Language.Metatheory.Acceptance
import Integration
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
    ``Transforms.Runtime.Smart.value_sum, ``Transforms.Runtime.Smart.same_catalog,
    ``Transforms.Runtime.Smart.Checked.value_sum, ``Transforms.Runtime.Smart.Checked.value_sum.accounted,
    ``Transforms.Runtime.Smart.Checked.value_sum.complete,
    ``Laws.Runtime.Smart.drop_zero, ``Laws.Runtime.Smart.keep_add,
    ``Laws.Runtime.Smart.permitted, ``Laws.Runtime.Smart.no_shortcut,
    ``Laws.Runtime.Smart.other_can_be_zero,
    ``Laws.Transform.law_rule, ``Laws.Transform.law_default, ``Laws.Transform.no_shortcut,
    ``Transforms.Substitution.Checked.eval_with, ``Transforms.Substitution.Checked.eval_with.complete,
    ``Transforms.Substitution.Checked.eval_with.accounted, ``Transforms.Substitution.Checked.eval_subst,
    ``Transforms.Substitution.Checked.eval_subst.complete, ``Transforms.Substitution.Checked.eval_subst.accounted,
    ``Transforms.Substitution.model_sound, ``Transforms.Substitution.correct, ``Transforms.Substitution.callable,
    ``Laws.Runtime.law_rule, ``Laws.Runtime.law_default,
    ``Transforms.Runtime.Checked.eval_simplify, ``Transforms.Runtime.Checked.eval_simplify.accounted,
    ``Transforms.Runtime.Checked.eval_simplify.complete, ``Transforms.Runtime.model_sound,
    ``Transforms.Runtime.correct, ``Transforms.Replay.polynomial_by_execution, ``Transforms.Compose.inline_and_simplify,
    ``CompilerTest.Model.valid_iff, ``CompilerTest.Model.simplify_owned, ``CompilerTest.Model.substitute_owned,
    ``CompilerTest.Model.pair_iff, ``CompilerTest.Model.exclusive_loan, ``CompilerTest.Model.release_sound,
    ``CompilerTest.Model.release_actual, ``CompilerTest.Model.release_unique, ``CompilerTest.Model.no_fixed_final,
    ``CompilerTest.Model.Selection.first_meaning, ``CompilerTest.Model.Selection.larger_meaning,
    ``CompilerTest.Model.Selection.first_verified, ``CompilerTest.Model.Selection.wrong_target,
    ``CompilerTest.Model.Selection.combine_meaning, ``CompilerTest.Model.Selection.ambiguous_dispatch,
    ``CompilerTest.Model.Selection.wrong_instance, ``CompilerTest.Model.Selection.wrong_trait, ``BorrowExperiment.owned_result,
    ``BorrowExperiment.first, ``BorrowExperiment.replace_in_block, ``BorrowExperiment.nested_frame]
  for (visitor, implementation) in [(``CompilerTest.Model.simplify_owned, ``Transforms.Runtime.correct),
      (``CompilerTest.Model.substitute_owned, ``Transforms.Substitution.correct)] do
    Svr.DependencyAudit.check [visitor]
      [implementation, ``CompilerTest.Model.interpreted, ``CompilerTest.Model.representable, ``CompilerTest.Model.selected] []
  Svr.DependencyAudit.check [``BorrowExperiment.owned_result]
    [``SafeProvider.verified, ``RawProvider.verified, ``CompilerTest.Model.pair_iff, ``CompilerTest.Model.selected,
     ``CompilerTest.Model.Selection.larger_meaning, ``Alaya.Library.interpret] []
  Svr.DependencyAudit.check [``Transforms.Compose.inline_and_simplify]
    [``Transforms.Substitution.correct, ``Transforms.Substitution.runs_iff, ``Transforms.Substitution.linked,
     ``Transforms.Substitution.Checked.eval_subst.judgment, ``Transforms.Substitution.Checked.eval_with.judgment,
     ``Laws.Math.Expressions.substVar]
    []
  Svr.DependencyAudit.check [``Transforms.Replay.polynomial_by_execution] [] [``Transforms.Substitution.correct]
  for root in [``Transforms.Replay.polynomial_by_execution, ``Transforms.Compose.inline_and_simplify] do
    Svr.DependencyAudit.check [root]
      [``Transforms.Runtime.correct, ``Transforms.Runtime.Smart.value_sum, ``Transforms.Runtime.Smart.Checked.value_sum.judgment,
       ``Laws.Runtime.Smart.drop_zero, ``Laws.Runtime.Smart.keep_add]
      [``Laws.Math.Expressions.evalSmartAdd]
  Svr.DependencyAudit.check [``Transforms.Replay.polynomial_by_rewrite] []
    [``Transforms.Runtime.correct, ``Transforms.Runtime.Smart.value_sum, ``Laws.Math.Expressions.evalSmartAdd]
  Alaya.Language.audit names
  logInfo "Checked the allowed axioms and implementation dependencies"
