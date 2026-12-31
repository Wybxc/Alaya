import Svr.Verification.Check
import Svr.DependencyAudit

/-! A shared loan is copied, projected, passed to a public slot, then
released before a write. Both copies can coexist with a frozen parent. -/
namespace SharedChecks
open Svr.Semantics Svr.Logic Svr.Rust
set_option maxHeartbeats 140000000
set_option maxRecDepth 20000

namespace Clients
#svr_clients "../../../examples/target/alaya/clients/shared/example.json"
end Clients

#svr_link "../../../examples/target/alaya/contracts/shared/example.json" using SharedChecks.Clients

#guard checked.«shared::replace_first».run 200 (ofFields [9,7,18]) ==
    .returned (ofFields [7,18,7])
#guard checked.«shared::observe_twice».run 200 (ofFields [1,2]) ==
    .returned (ofFields [1,1,2])
#guard checked.«shared::copy_second».run 200 (ofFields [12,7,8]) ==
    .returned (ofFields [8,7,8])

private def extent : Option (Int × List Int) := do
  let cell := RustType.int ⟨2,2⟩ .u16
  let (xs,h) ← reserveObjects .empty [.product ⟨4,2⟩ none [(0,cell),(2,cell)]]
  let t ← storeFields h xs [13,42]
  let base ← xs[0]?
  let (.returned r,u) := checked.«shared::extent».image.runIn 80 t [base] (ofFields [2])
    | none
  return (r 0,← loadFields u xs)

#guard extent == some (2,[13,42])

theorem frozen (s r : Values) (post : checked.«shared::inspect».spec.contract.post s r) :
    r 1 = s 0 ∧ r 2 = s 1 := by
  have h := post.2.2.2
  simp [checked.«shared::inspect».spec,Svr.Spec.PublicSpec.clauses,
    Scalar.eval,Op.apply,bit,get_snapshot] at h
  exact ⟨h.1,h.2.1⟩

run_meta do
  Svr.DependencyAudit.check [``checked.«shared::replace_first».total]
    [``Clients.checked.«shared::replace_first».cfg, ``Svr.Verification.reuseCFG,
     ``checked.«shared::inspect».provides, ``Svr.Logic.TypedStatement.call] []
  Alaya.Language.audit [``frozen, ``checked.«shared::extent».total, ``checked.«shared::replace_first».total,
    ``checked.«shared::observe_twice».implementsBytes, ``checked.«shared::copy_second».total]

end SharedChecks
