import Svr.VC.Interference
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

open Spatial.Shared
open Svr.VC.Interference

private def evenByte (z : Int) := 0 ≤ z ∧ z ≤ 255 ∧ z % 2 = 0
private def observed (r : Values) := evenByte (r 0) ∧ evenByte (r 1)

private theorem steps :
    Svr.VC.Interference.start checked.«atomics::increment».source evenByte observed
      noCuts (ofFields [254]) (checked.«atomics::increment».source.fragments.entryExtra+1) := by
  svr_interference
  simp [observed,evenByte,Values.get,ofFields]
  <;> (repeat' first | apply And.intro | intro) <;> omega

private theorem thread (mode : Svr.Spec.Correctness) (x : Field)
    (ty : x.type = ⟨⟨1,1⟩,false,.integer⟩)
    (placed : Memory.Placed checked.«atomics::increment».image.body.cfg.signature.owners [x]) :
    Worker ⟨x,evenByte⟩ mode observed checked.«atomics::increment».image (ofFields [254])
      (checked.«atomics::increment».source.fragments.entryExtra+2) := by
  refine straight (u := checked.«atomics::increment».source) rfl rfl rfl ?_ steps
  refine ⟨rfl,?_,rfl,by decide,placed,rfl,?_⟩
  · change _ = [x.type]
    rw [ty]; rfl
  · intro v hv
    exact ⟨hv.1,hv.2.1,trivial⟩

/-- Two actual Rust frames share a single byte. The initial value 254
wraps on the first RMW. Other steps, including either observation at
return, may interleave in any order. -/
theorem parallel (h : Radium.Heap) (x : Field)
    (ty : x.type = ⟨⟨1,1⟩,false,.integer⟩)
    (placed : Memory.Placed checked.«atomics::increment».image.body.cfg.signature.owners [x])
    (live : Memory.Available h x) (initial : x.load h = some 254)
    (room : let cost := objectCost checked.«atomics::increment».image.body.cfg.objects
            Memory.Room h (cost + cost)) :
    let e := Boundary.Expr.call checked.«atomics::increment».image ⟨ofFields [254],[x]⟩
    Spatial.Guarantee .total (.seq (.fork e) (fun _ => e)) h
      (fun r => observed r.observation) :=
  workers (thread .total x ty placed) (thread .total x ty placed) ⟨live,initial,by change evenByte 254; unfold evenByte; decide⟩ room

/-- The preconditions have a witness in the actual allocator. Starting
with empty memory suffices for a shared cell and both private stacks. -/
theorem initialized : ∃ x : Field, ∃ h : Radium.Heap, x.load h = some 254 ∧
    let e := Boundary.Expr.call checked.«atomics::increment».image ⟨ofFields [254],[x]⟩
    Spatial.Guarantee .total (.seq (.fork e) (fun _ => e)) h
      (fun r => observed r.observation) := by
  let i := checked.«atomics::increment».image
  let cost := objectCost i.body.cfg.objects
  have layout : Memory.WellFormed i.body :=
    Svr.VC.Source.checkedLayout (t := checked.«atomics::increment».source) rfl
  have fit : fits (ofFields [254]) 0 i.body.cfg.signature.inputs := by
    change 0 ≤ (254 : Int) ∧ (254 : Int) ≤ 255 ∧ True
    decide
  obtain ⟨⟨xs,h⟩,_,args,room⟩ := Memory.prepare (image := i) (n := cost + cost)
    layout (by unfold Memory.Room; decide +revert) fit rfl
  have shape : xs.map Field.type = [⟨⟨1,1⟩,false,.integer⟩] := args.types
  obtain ⟨x,rfl,ty⟩ := List.map_eq_singleton_iff.mp shape
  have load : loadFields h [x] = some [254] := args.contents
  have initial : x.load h = some 254 := by
    cases eq : x.load h <;> simp [loadFields,eq] at load
    exact congrArg some load
  exact ⟨x,h,initial,parallel h x ty args.placed (args.ready.valid x (by simp)) initial room⟩

private theorem serviceCycle :
    preserve checked.«atomics::tick_forever».source evenByte (fun _ => False)
      checked.«atomics::tick_forever».source.fragments (fun _ _ => True) := by
  svr_interference
  simp [evenByte]
  <;> (repeat' first | apply And.intro | intro) <;> omega

private theorem serviceStart :
    Svr.VC.Interference.start checked.«atomics::tick_forever».source evenByte (fun _ => False)
      (boundary checked.«atomics::tick_forever».source.fragments (fun _ _ => True))
      (ofFields [254]) (checked.«atomics::tick_forever».source.fragments.entryExtra+1) := by
  svr_interference
  simp [evenByte]
  <;> (repeat' first | apply And.intro | intro) <;> omega

/-- A foreground increment remains safe even with a child allowed to
run forever. No progress assumption on the scheduler is needed. -/
theorem withService (h : Radium.Heap) (x : Field)
    (ty : x.type = ⟨⟨1,1⟩,false,.integer⟩)
    (placed : Memory.Placed checked.«atomics::increment».image.body.cfg.signature.owners [x])
    (live : Memory.Available h x) (initial : x.load h = some 254)
    (room : Memory.Room h (objectCost checked.«atomics::increment».image.body.cfg.objects +
      objectCost checked.«atomics::tick_forever».image.body.cfg.objects)) :
    let args : Boundary.Arguments := ⟨ofFields [254],[x]⟩
    Spatial.Guarantee .partial
      (.seq (.fork (.call checked.«atomics::tick_forever».image args))
        (fun _ => .call checked.«atomics::increment».image args)) h
      (fun r => observed r.observation) := by
  have ticking : Worker ⟨x,evenByte⟩ .partial (fun _ => False)
      checked.«atomics::tick_forever».image (ofFields [254])
      (checked.«atomics::tick_forever».source.fragments.entryExtra+2) :=
    service (u := checked.«atomics::tick_forever».source) rfl rfl rfl
      ((thread .partial x ty placed).args.retarget rfl) serviceCycle serviceStart
  exact workers (thread .partial x ty placed) ticking ⟨live,initial,by
    change evenByte 254
    unfold evenByte
    decide⟩ room

/-- A subtraction by one is valid Rust but cannot preserve this
protocol. In particular a zero cell becomes 255. -/
theorem incompatible :
    ¬ Svr.VC.Interference.start checked.«atomics::decrement».source evenByte
      (fun _ => True) noCuts (ofFields [0])
      (checked.«atomics::decrement».source.fragments.entryExtra+1) := by
  svr_interference
  repeat' first | refine Exists.intro (0 : Int) ?_ | apply And.intro | intro
  all_goals simp [evenByte] at *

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
  Svr.DependencyAudit.check [``initialized]
    [``Spatial.Parallel.guarantee, ``Svr.VC.Interference.worker,
     ``Svr.VC.inspect_sound, ``TypedStatement.moveRmw, ``Memory.prepare] []
  Svr.DependencyAudit.check [``withService]
    [``Spatial.Parallel.guarantee, ``Svr.VC.Interference.service, ``TypedStatement.moveRmw] []
  Alaya.Language.audit [``initialized, ``withService, ``incompatible]
  Svr.DependencyAudit.check [``checked.«atomics::increment».total]
    [``Svr.Logic.TypedStatement.moveRmw, ``Svr.Rust.Rmw.run_of] []
  Alaya.Language.audit [``wrapping, ``checked.«atomics::exchange».total,
    ``checked.«atomics::decrement».total, ``checked.«atomics::increment_signed».implementsBytes,
    ``checked.«atomics::replace_and_read».total]

end AtomicChecks
