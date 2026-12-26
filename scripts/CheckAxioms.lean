import Svr
import ProofBook
import ComposeBook
import BorrowExperiment
import LimitLink
import CompositionBook
import WitnessBook
import FunctionBook
import CalculationBook
import StructuralBook
import CaptureBook
import DecisionBook
import InductionBook
import EnvironmentBook
import FocusedBook
import NestingBook
import ReplacementBook
import BranchBook
import LambdaBook
import TypingBook
import TransportBook

/-! Audit the installed statements across the public package boundary.
The per-module audits cover intermediate theorems as well. -/
open Lean

run_meta do
  let names := [
    ``Alaya.Library.unfoldCall_sound, ``Alaya.Evidence.compiled_complete,
    ``Alaya.Proof.Acceptance.validated_iff, ``Alaya.Evidence.validated_facts,
    ``Alaya.Evidence.validated_replay, ``Alaya.Program.Plan.Context.replace,
    ``Alaya.Program.byExistence, ``Alaya.Program.replace_under,
    ``Svr.Evidence.Surface.relative_complete, ``Svr.Evidence.Surface.same_checker,
    ``Svr.Proofs.Review.sequence, ``Svr.Proofs.Review.Sequence.focus,
    ``Svr.Proofs.Review.current_tables, ``Svr.Proofs.Review.export_laws,
    ``Svr.Proofs.Review.fixed_in_book, ``Svr.Proofs.Review.all_source,
    ``Svr.Proofs.Review.review_rule, ``Svr.Proofs.Review.installed_root,
    ``Svr.Proofs.Review.first, ``Svr.Evidence.Surface.print_closed,
    ``Svr.Evidence.Surface.singleton_answers, ``Svr.Evidence.Surface.singleton_replay,
    ``Svr.Evidence.Surface.FileProof.printed, ``Svr.Evidence.Surface.FileProof.compiled,
    ``Svr.Evidence.Surface.FileProof.focus, ``Svr.Evidence.Surface.explicit_file,
    ``Svr.Evidence.Surface.submitted_file, ``Svr.Evidence.Surface.write_module,
    ``Svr.Evidence.Surface.checked_module,
    ``Svr.Evidence.Surface.write_closed, ``Svr.Evidence.Surface.checked_closed,
    ``Svr.Proofs.Basis.excluding_rules, ``Svr.Proofs.Basis.excluding_defaults,
    ``Svr.Proofs.Basis.excluding_one, ``Svr.Proofs.Basis.excluding_none,
    ``Svr.Proofs.Basis.filtered_rules, ``Svr.Proofs.Basis.filtered_defaults,
    ``Svr.Proofs.Basis.provider_catalog, ``Svr.Proofs.Basis.provider_rules,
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
    ``Svr.Proofs.Boundary.mem_linked, ``Svr.Proofs.Authored.hole_subset,
    ``Svr.Proofs.Focus.restrict_names, ``Svr.Proofs.Focus.restrict_locals,
    ``Svr.Proofs.Focus.restrict_rules,
    ``Svr.Proofs.Intent.aligned, ``Svr.Proofs.Intent.matches_source, ``Svr.Proofs.Intent.align_iff,
    ``Svr.Proofs.Intent.CaseScope.read_split, ``Svr.Proofs.Intent.Frame.siblings,
    ``Svr.Proofs.Intent.Frame.branch, ``Svr.Proofs.Intent.Frame.structural,
    ``Svr.Proofs.Intent.Frame.afterCall, ``Svr.Proofs.Intent.Frame.opened,
    ``Svr.Proofs.Intent.Location.recover, ``Svr.Proofs.Intent.Location.program,
    ``Svr.Proofs.Accounted.replace_segment, ``BranchBook.same_interface, ``BranchBook.focused,
    ``BranchBook.visible_and_hidden, ``BranchBook.old_closed, ``BranchBook.added_closed, ``BranchBook.recombine, ``BranchBook.filter_length_le,
    ``Svr.Proofs.Intent.Frame.trans, ``Svr.Proofs.Intent.Frame.program,
    ``Svr.Proofs.Intent.Frame.localBody, ``Svr.Proofs.Intent.Frame.argument,
    ``Svr.Proofs.Intent.Frame.afterLet, ``Svr.Proofs.Intent.Frame.afterFact,
    ``Svr.Proofs.Intent.Frame.underPolicy, ``Svr.Proofs.Intent.Frame.afterPackage,
    ``Svr.Proofs.Accounted.replace, ``Svr.Proofs.FixedAnswer.replay, ``Svr.Proofs.FixedAnswers.agree,
    ``Svr.Proofs.CheckedJobs.no_search, ``Svr.Proofs.CheckedJobs.submit,
    ``ReplacementBook.Argument.focused, ``ReplacementBook.same_interface,
    ``ReplacementBook.old_closed, ``ReplacementBook.added_closed,
    ``ReplacementBook.recombine, ``ReplacementBook.compose,
    ``Svr.Proofs.ProofSignature.lower_statement, ``Svr.Proofs.ProofSignature.lower_ofLaw,
    ``Svr.Proofs.ProofSignature.relative_complete, ``Svr.Proofs.unpack_wp,
    ``Svr.Proofs.Specification.relative_complete, ``Svr.Proofs.Acceptance.complete,
    ``Svr.Proofs.Rust.FunctionSource.header_ok, ``Svr.Proofs.Rust.FunctionSource.lower_header,
    ``Svr.Proofs.Rust.FunctionSource.read_source, ``Svr.Proofs.Rust.FunctionSource.faithful,
    ``Svr.Proofs.Rust.FunctionSource.relative_complete, ``Svr.Proofs.Rust.FunctionSource.same_review,
    ``Svr.Proofs.Acceptance.function_complete,
    ``Svr.Proofs.Acceptance.text_complete, ``Svr.Proofs.Acceptance.permittedFacts,
    ``Svr.Owned.Checked.eval_simplify, ``Svr.Owned.Checked.eval_simplify.accounted,
    ``Svr.Owned.Checked.eval_simplify.complete, ``Svr.Owned.model_sound,
    ``Svr.Owned.correct, ``Svr.Replay.polynomial_by_execution, ``Svr.Compose.inline_and_simplify,
    ``BorrowExperiment.first, ``BorrowExperiment.replace_in_block, ``BorrowExperiment.nested_frame,
    ``Svr.Link.Permissions.public_names, ``Svr.Link.Permissions.registry, ``Svr.Link.Permissions.unchanged,
    ``Svr.Link.Permissions.planner, ``Svr.Link.Permissions.source,
    ``Svr.Link.Trace.matches_iff, ``Svr.Link.Trace.logical_only, ``Svr.Link.Trace.local_trace,
    ``Svr.Link.Trace.matched, ``Svr.Link.Trace.no_fresh,
    ``Svr.Limits.Client.inOrder_iff, ``Svr.Limits.Client.combined, ``Svr.Limits.Explicit.ClientWP,
    ``Svr.Limits.Explicit.Consuming.three.accounted, ``Svr.Limits.Explicit.Consuming.three.complete,
    ``LimitLink.direct, ``LimitLink.actual, ``LimitLink.three, ``ProofBook.reverse_reverse, ``ProofBook.filter_length_le,
    ``ProofBook.eval_subst, ``ProofBook.two_steps, ``WitnessBook.unpack, ``WitnessBook.map,
    ``Svr.Proofs.Calculation.check_iff, ``Svr.Proofs.Calculation.compose, ``Svr.Proofs.Calculation.replace,
    ``Alaya.Proof.AtStep.normal_faithful, ``Alaya.Proof.AtStep.beta_sound,
    ``Alaya.Proof.AtStep.convert_iff, ``Alaya.Proof.AtStep.convert_sound,
    ``Svr.Proofs.Abbreviations.fill_insert, ``Svr.Proofs.Abbreviations.expand_insert,
    ``Svr.Proofs.Abbreviations.enter_terms, ``Svr.Proofs.Abbreviations.frame,
    ``Alaya.Proof.compile_history, ``Alaya.Proof.History.reference,
    ``Alaya.Proof.Acceptance.validated_history,
    ``Svr.Proofs.Review.installed, ``Svr.Proofs.Review.explicit_answers,
    ``Svr.Proofs.Review.matching, ``Svr.Proofs.Review.installed_all,
    ``Svr.Proofs.Review.explicit, ``Svr.Proofs.Review.reviewed,
    ``Svr.Proofs.Review.source, ``Svr.Proofs.Review.requirement,
    ``Svr.Proofs.Capture.inherited, ``Svr.Proofs.Capture.new_induction, ``Svr.Proofs.Capture.selects_iff,
    ``Svr.Proofs.Capture.checked, ``Svr.Proofs.Capture.no_field, ``Svr.Proofs.Capture.common_field,
    ``Svr.Proofs.Forward.expand_iff, ``Svr.Proofs.Forward.width_unique, ``Svr.Proofs.Forward.fill_formal,
    ``Svr.Proofs.Forward.lookup_formal, ``Svr.Proofs.Forward.explicit,
    ``Svr.Proofs.Forward.key_written, ``Svr.Proofs.Forward.forwarded, ``Svr.Proofs.Forward.preserved,
    ``Svr.Proofs.Forward.checked,
    ``Svr.Proofs.Intent.required_field, ``CaptureBook.reverse_reverse, ``CaptureBook.closure,
    ``CaptureBook.local_lemma, ``CaptureBook.package, ``CaptureBook.Checked.reverse_reverse.accounted,
    ``Svr.Proofs.Beta.compile, ``Svr.Proofs.Beta.checked, ``Svr.Proofs.Beta.Agree.holds,
    ``Svr.Proofs.Beta.checked_inputs, ``Svr.Proofs.Beta.validated, ``Svr.Proofs.Beta.AgreeAt.agree,
    ``EnvironmentBook.assigned, ``EnvironmentBook.assigned_source, ``EnvironmentBook.reviewed,
    ``EnvironmentBook.eval_subst, ``Svr.Proofs.Accounted.position,
    ``Svr.Proofs.Review.installed_via, ``Svr.Proofs.Review.source_via,
    ``Svr.Proofs.Review.Covers.requirement, ``Svr.Proofs.Refine.planned, ``Svr.Proofs.Refine.envelope,
    ``Svr.Proofs.Review.complete_gaps, ``Svr.Proofs.Review.MixedJob.refined,
    ``Svr.Proofs.Review.materialized, ``Svr.Proofs.Review.expanded, ``Svr.Proofs.Review.mixed_source,
    ``Svr.Proofs.Review.fixed_requirement, ``Svr.Proofs.Review.MixedJob.gap_verified,
    ``FocusedBook.same_row, ``FocusedBook.requested, ``FocusedBook.positions,
    ``FocusedBook.reviewed, ``FocusedBook.checked_constant, ``FocusedBook.eval_subst,
    ``FocusedBook.Checked.eval_subst.accounted,
    ``Svr.Proofs.Review.Agreement.same_checker, ``DecisionBook.agreement, ``DecisionBook.accounts,
    ``DecisionBook.different, ``DecisionBook.filter_length_le, ``DecisionBook.Written.filter_length_le,
    ``DecisionBook.Written.filter_length_le.accounted, ``DecisionBook.Inferred.filter_length_le.accounted,
    ``Svr.Proofs.Congruence.Placement.paths_distinct,
    ``Svr.Proofs.Congruence.Placement.choices_nodup, ``Svr.Proofs.Congruence.Placement.zero_iff,
    ``Svr.Proofs.Congruence.Placement.one_iff, ``Svr.Proofs.Congruence.Placement.many_iff,
    ``Svr.Proofs.Congruence.Placement.Frontier.align_single,
    ``Svr.Proofs.Congruence.Placement.Frontier.result_eq,
    ``Svr.Proofs.Congruence.Placement.Frontier.none_iff,
    ``Svr.Proofs.Congruence.Placement.Frontier.unique_iff,
    ``Svr.Proofs.Congruence.Placement.Frontier.ambiguous_iff,
    ``Svr.Proofs.Congruence.Placement.Frontier.recovered,
    ``Svr.Proofs.Congruence.Placement.Frontier.denote,
    ``Svr.Proofs.Congruence.Placement.choices_iff, ``Svr.Proofs.Congruence.Placement.selected,
    ``Svr.Proofs.Congruence.Placement.ambiguous, ``Svr.Proofs.Congruence.Placement.unique_recovery,
    ``Svr.Proofs.Congruence.Placement.Count.continueAt, ``Svr.Proofs.Congruence.Placement.denote,
    ``Svr.Proofs.Congruence.Placement.first_ambiguous, ``Svr.Proofs.Congruence.Placement.second_unique,
    ``Svr.Proofs.Congruence.same_type, ``Svr.Proofs.Congruence.exact_inputs, ``Svr.Proofs.Congruence.Tree.transfer,
    ``Svr.Proofs.Congruence.denote_eq, ``Svr.Proofs.Congruence.Tree.swap_spec,
    ``Svr.Proofs.Congruence.transport,
    ``Svr.Proofs.CompositionRule.select_iff, ``Svr.Proofs.Calculation.authorized_iff,
    ``Svr.Proofs.Calculation.checkRows_iff, ``Svr.Proofs.Calculation.Continue.replace,
    ``Svr.Proofs.Calculation.Typed.checkRows_iff, ``Svr.Proofs.Calculation.Typed.Continue.replace,
    ``Svr.Proofs.Calculation.Typed.permitted_iff, ``Svr.Proofs.Calculation.Typed.compose,
    ``Svr.Proofs.Calculation.Typed.eq_trans_only, ``Svr.Proofs.Calculation.Typed.Continue.common,
    ``CalculationBook.filter_length_le,
    ``Svr.Proofs.Calculation.composeRows, ``Svr.Proofs.Calculation.homogeneous_iff,
    ``Svr.Proofs.Recovery.lower_iff, ``Svr.Proofs.Recovery.unique, ``Svr.Proofs.Recovery.no_escape,
    ``NestingBook.map, ``NestingBook.compose, ``NestingBook.by_cases, ``NestingBook.strengthen,
    ``InductionBook.filter_length_le, ``InductionBook.eval_subst,
    ``StructuralBook.append_assoc, ``StructuralBook.reverse_append, ``StructuralBook.reverse_reverse,
    ``CalculationBook.chain, ``CalculationBook.twice, ``CalculationBook.two_steps,
    ``FunctionBook.trans, ``FunctionBook.unpack, ``FunctionBook.apply,
    ``FunctionBook.map, ``FunctionBook.two_steps,
    ``CompositionBook.chain, ``CompositionBook.abstract_value, ``LambdaBook.substitution,
    ``LambdaBook.preservation, ``TypingBook.substitution, ``TypingBook.preservation,
    ``TypingBook.underBinder, ``TransportBook.substitution, ``TransportBook.preservation]
  -- The same dependency test must detect the casts in the earlier proof.
  Svr.DependencyAudit.check [``TypingBook.preservation]
    [``TypingBook.Checked.substitution, ``Svr.Stlc.castTm, ``Svr.Stlc.castTp] []
  Svr.DependencyAudit.check [``TransportBook.preservation]
    [``TransportBook.Checked.substitution] [``Svr.Stlc.castTm, ``Svr.Stlc.castTp]
  Svr.DependencyAudit.check [``Svr.Compose.inline_and_simplify]
    [``Svr.Substitution.correct, ``Svr.Substitution.runs_iff, ``Svr.Substitution.linked,
     ``Svr.Substitution.Checked.eval_subst.judgment, ``Svr.Substitution.Checked.eval_with.judgment,
     ``Alaya.Examples.Expressions.substVar]
    [``ProofBook.eval_subst, ``ProofBook.Checked.eval_subst, ``EnvironmentBook.eval_subst]
  Svr.DependencyAudit.check [``Svr.Replay.polynomial_by_execution] [] [``Svr.Substitution.correct]
  for root in [``Svr.Replay.polynomial_by_execution, ``Svr.Compose.inline_and_simplify] do
    Svr.DependencyAudit.check [root]
      [``Svr.Owned.correct, ``Svr.Owned.Smart.value_sum, ``Svr.Owned.Smart.Checked.value_sum.judgment,
       ``Svr.Owned.Smart.drop_zero, ``Svr.Owned.Smart.keep_add]
      [``Alaya.Examples.Expressions.evalSmartAdd]
  Svr.DependencyAudit.check [``Svr.Replay.polynomial_by_rewrite] []
    [``Svr.Owned.correct, ``Svr.Owned.Smart.value_sum, ``Alaya.Examples.Expressions.evalSmartAdd]
  Svr.audit names
  for name in names do
    logInfo m!"{name}  {← collectAxioms name}"
