import Alaya.Language.Metatheory.Acceptance
import Integration
import ModelControls
import BorrowExperiment

/-! Audit the installed implementation statements across the module boundaries.
The shared language and example profiles have their own kernel audits. -/
open Lean

run_meta do
  let names := [
    ``Alaya.Language.Acceptance.function_complete,
    ``Alaya.Language.Rust.FunctionSource.relative_complete,
    ``Laws.Runtime.Smart.drop_zero, ``Laws.Runtime.Smart.keep_add,
    ``Laws.Runtime.Smart.permitted, ``Laws.Runtime.Smart.no_shortcut,
    ``Laws.Runtime.Smart.other_can_be_zero,
    ``Laws.Transform.law_rule, ``Laws.Transform.law_default, ``Laws.Transform.no_shortcut,
    ``Laws.Runtime.law_rule, ``Laws.Runtime.law_default,
    ``CompilerTest.Model.valid_iff,
    ``CompilerTest.Model.pair_iff, ``CompilerTest.Model.exclusive_loan, ``CompilerTest.Model.release_sound,
    ``CompilerTest.Model.release_actual, ``CompilerTest.Model.release_unique, ``CompilerTest.Model.no_fixed_final,
    ``CompilerTest.Model.Selection.first_meaning, ``CompilerTest.Model.Selection.larger_meaning,
    ``CompilerTest.Model.Selection.first_verified, ``CompilerTest.Model.Selection.wrong_target,
    ``CompilerTest.Model.Selection.combine_meaning, ``CompilerTest.Model.Selection.ambiguous_dispatch,
    ``CompilerTest.Model.Selection.wrong_instance, ``CompilerTest.Model.Selection.wrong_trait, ``BorrowExperiment.owned_result,
    ``BorrowExperiment.first, ``BorrowExperiment.replace_in_block, ``BorrowExperiment.nested_frame]
  Svr.DependencyAudit.check [``BorrowExperiment.owned_result]
    [``SafeProvider.verified, ``RawProvider.verified, ``CompilerTest.Model.pair_iff, ``CompilerTest.Model.selected,
     ``CompilerTest.Model.Selection.larger_meaning, ``Alaya.Library.interpret] []
  Alaya.Language.audit names
  logInfo "Checked the allowed axioms and implementation dependencies"
