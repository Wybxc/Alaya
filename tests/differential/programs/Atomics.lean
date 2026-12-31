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

/-- Stop immediately after the real Rust read-modify-write, before
the function produces the final observation for its borrowed field. -/
private def throughUpdate : Nat → Machine → Option Machine
  | 0, _ => none
  | n+1, m => do
    let .running image c .. := m.config | none
    let (action,_) ← (fetch image.body c).toOption
    let (_,next) ← step m
    match action with
    | .rmw .. => return next
    | _ => throughUpdate n next

/-- Enter two actual Rust frames before returning from either. Test both
return orders on one physical heap, with a disjoint byte as a frame. -/
private def interleave (firstReturns : Bool) :
    Option (List Int × List Int × List Int) := do
  let ty := RustType.int ⟨1,1⟩ .u8
  let ([counter,other],h) ← reserveObjects .empty [ty,ty] | none
  let h ← storeFields h [counter,other] [254,37]
  let i := checked.«atomics::increment».image
  let left ← start i h [counter] (ofFields [254])
  let right ← start i left.heap [counter] (ofFields [254])
  let left ← throughUpdate 60 ⟨left.config,right.heap⟩
  let (a,b) := if firstReturns then (left.config,right.config) else (right.config,left.config)
  let (.returned x,t) := runHeap 60 ⟨a,left.heap⟩ | none
  let (.returned y,u) := runHeap 60 ⟨b,t⟩ | none
  return (x.data,y.data,← loadFields u [counter,other])

#guard interleave true == some ([254,0],[0,2],[2,37])
#guard interleave false == some ([0,2],[254,2],[2,37])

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
