import LimitClient
import LimitProvider

namespace LimitLink
open Svr.Limits

run_meta do
  let .ok (_, v) := fromPublic LimitExports.header | throwError "bad public signature"
  let .ok p := Implementation.parse LimitProvider.source | throwError "bad provider"
  unless LimitProvider.header == LimitExports.header do throwError "link: stale interface"
  finish v p LimitProvider.source LimitProvider.dispatch LimitClient.source LimitClient.dispatch
    ``ClientWP ``VerifiedProvider `LimitLink.actual
  finish v p LimitProvider.source LimitProvider.dispatch LimitClient.source LimitClient.dispatch
    ``Explicit.ClientWP ``VerifiedProvider `LimitLink.direct

#print axioms LimitLink.actual
#print axioms LimitLink.direct

/-- The returned word is above all three actual inputs. -/
theorem three (a b c : Int) (ha : Client.word a) (hb : Client.word b) (hc : Client.word c) :
    let top := Client.code.execute (Implementation.run LimitProvider.program) a b c
    Client.word top ∧ a ≤ top ∧ b ≤ top ∧ c ≤ top := by
  obtain ⟨safe, left, right⟩ := actual.2.2 a b c ha hb hc
  exact ⟨safe, left.1, left.2, right.2⟩

run_meta do
  Svr.DependencyAudit.check [``LimitProvider.combined]
    [``VerifiedProvider, ``Svr.Model.Selection.combine_meaning, ``Alaya.Library.interpret] []
  Svr.DependencyAudit.check [``direct]
    [``Explicit.ClientWP, ``VerifiedProvider, ``LimitExports.Checked.through]
    [``actual, ``ClientWP, ``LimitExports.Checked.maximum]
run_meta Alaya.Language.audit [``actual, ``direct, ``three,
    ``Alaya.Language.Permissions.public_names, ``Alaya.Language.Permissions.registry, ``Alaya.Language.Permissions.unchanged,
    ``Alaya.Language.Permissions.planner, ``Alaya.Language.Permissions.source,
    ``Svr.Link.Trace.matches_iff, ``Svr.Link.Trace.logical_only, ``Svr.Link.Trace.local_trace,
    ``Svr.Link.Trace.matched, ``Svr.Link.Trace.no_fresh,
    ``Svr.Limits.Client.inOrder_iff, ``Svr.Limits.Client.combined, ``Svr.Limits.Explicit.ClientWP,
    ``Svr.Limits.Explicit.Consuming.three.accounted, ``Svr.Limits.Explicit.Consuming.three.complete]

end LimitLink
