import Svr.Verification.Check
import Svr.DependencyAudit

/-! Real machine words, including both ends of the signed interval. -/
namespace AtomicChecks
open Svr.Semantics Svr.Logic Svr.Rust
set_option maxHeartbeats 140000000
set_option maxRecDepth 20000

namespace Clients
#svr_clients "../../../examples/target/alaya/clients/atomics/example.json"
end Clients

#svr_link "../../../examples/target/alaya/contracts/atomics/example.json" using AtomicChecks.Clients

#guard checked.«atomics::replace_and_read».run 200 (ofFields [42,7]) ==
    .returned (ofFields [42,7,7])
#guard checked.«atomics::exchange».run 100 (ofFields [-32768,32767]) ==
    .returned (ofFields [-32768,32767])
#guard checked.«atomics::increment».run 100 (ofFields [254]) ==
    .returned (ofFields [254,0])
#guard checked.«atomics::decrement».run 100 (ofFields [0]) ==
    .returned (ofFields [0,255])
#guard checked.«atomics::increment_signed».run 100 (ofFields [127]) ==
    .returned (ofFields [127,-127])

theorem wrapping (s r : Values)
    (post : checked.«atomics::increment».spec.contract.post s r) :
    r 0 = s 0 ∧ r 1 = (s 0 + 2) % 256 := by
  have bounds : 0 ≤ r 1 ∧ r 1 ≤ 255 := ⟨post.1.2.2.1,post.1.2.2.2.1⟩
  have law := post.2.2.2
  have size : checked.«atomics::increment».spec.signature.inputs.length = 1 := rfl
  simp only [checked.«atomics::increment».spec,Svr.Spec.PublicSpec.clauses] at size
  simp [checked.«atomics::increment».spec,Svr.Spec.PublicSpec.clauses,Scalar.eval,Op.apply,
    bit,get_snapshot,size] at law
  clear post
  omega

run_meta do
  Svr.DependencyAudit.check [``checked.«atomics::increment».total]
    [``Svr.Logic.TypedStatement.moveRmw, ``Svr.Rust.Rmw.run_of] []
  Alaya.Language.audit [``wrapping, ``checked.«atomics::exchange».total,
    ``checked.«atomics::decrement».total, ``checked.«atomics::increment_signed».implementsBytes,
    ``checked.«atomics::replace_and_read».total]

end AtomicChecks
