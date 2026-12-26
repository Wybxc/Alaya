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

#print axioms LimitLink.actual

def provider : Implementation.Program :=
  (Implementation.parse LimitProvider.source).toOption.get (by rfl)

/-- The returned word is above all three actual inputs. -/
theorem three (a b c : Int) (ha : Client.word a) (hb : Client.word b) (hc : Client.word c) :
    let top := Client.code.execute (Implementation.run provider) a b c
    Client.word top ∧ a ≤ top ∧ b ≤ top ∧ c ≤ top := by
  obtain ⟨safe, left, right⟩ := actual.2.2 a b c ha hb hc
  exact ⟨safe, left.1, left.2, right.2⟩

run_meta Svr.audit [``actual, ``three]

end LimitLink
