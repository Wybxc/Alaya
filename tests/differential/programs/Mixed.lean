import Svr.Verification.Check
import Svr.DependencyAudit
import Alaya.BI.Basis

/-! Reconstruct the contract without using the generated predicates.
Execute with two separate allocations and an untouched slice frame. -/
namespace MixedChecks
open Svr.Semantics Svr.Rust Svr.Logic.Spatial Svr.VC
set_option maxRecDepth 24000
set_option maxHeartbeats 180000000

namespace Clients
run_cmd do
  Svr.Verification.clientsFile Alaya.BI.profile
    "../../../examples/target/alaya/clients/mixed/example.json"
end Clients

run_cmd do
  Svr.Verification.checkFile Alaya.BI.profile
    "../../../examples/target/alaya/contracts/mixed/example.json" (some `MixedChecks.Clients)

def replaceSpec (before : Int) : Resource.Contract :=
  fun _ b =>
    ⟨fun cell s => Alaya.BI.sep b
        (Alaya.BI.emptyFact b ((bit (s 1 < s 0) = 1 ∧ bit (s 2 < 65535) = 1 ∧ True) ∧ True))
        (cell 0 (s 1) before),
     fun cell s r => Alaya.BI.sep b (Alaya.BI.emptyFact b (True ∧ r 1 = s 2 + 1))
        (Alaya.BI.sep b (Alaya.BI.emptyFact b (before = r 0)) (cell 0 (s 1) (s 3)))⟩

theorem replace (before : Int) :
    Svr.Verification.Assertions.Realizes checked.«mixed::replace».image (replaceSpec before) :=
  checked.«mixed::replace».spatial before

run_meta do
  Svr.DependencyAudit.check [``replace]
    [``Resource.certify, ``Resource.reading, ``Resource.writing,
     ``Executes.load, ``Executes.store, ``Conditions.Checked.tracedSpec,
     ``Resource.Implements.fields, ``Conditions.ofFields, ``Clients.checked.«mixed::replace».cfg,
     ``Resource.fieldAt, ``Checkpoint.localRule, ``Svr.Verification.Assertions.fieldCut] []
  Svr.DependencyAudit.check [``Clients.checked.«mixed::replace».cfg]
    [``Resource.calling] [``checked.«mixed::advance».provides]
  Svr.DependencyAudit.check [``Clients.checked.«mixed::twice_by».spatial]
    [``Resource.calling, ``Svr.Verification.Assertions.openSpatial]
    [``checked.«mixed::replace».provides]
  Svr.DependencyAudit.check [``checked.«mixed::twice».spatial]
    [``Clients.checked.«mixed::twice_by».cfg, ``checked.«mixed::replace».provides,
     ``Executes.call, ``Suspended.push, ``Svr.Logic.Memory.Holds.resumeOn] []
  Alaya.Language.audit [``replace, ``checked.«mixed::twice».spatial]

private def execute (image : Image) (i counter : Int) : Option (List Int × List Int) := do
  let cell := RustType.int ⟨2,2⟩ .u16
  let buffer := RustType.product ⟨6,2⟩ none ((List.range 3).map fun n => (2*n,cell))
  let (xs,h) ← reserveObjects .empty [cell,buffer]
  let t ← storeFields h xs [counter,13,42,12]
  let count ← xs[0]?
  let base ← xs[1]?
  let (.returned r,u) := image.runIn 400 t [count,base]
    (ofFields [3,i,counter,55]) | none
  return (r.data,← loadFields u xs)

#guard execute checked.«mixed::replace».image 1 9 == some ([42,10],[10,13,55,12])
#guard execute checked.«mixed::replace».image 0 65534 == some ([13,65535],[65535,55,42,12])
#guard execute checked.«mixed::replace».image 3 9 == none
-- The release-mode addition wraps outside the public precondition.
#guard execute checked.«mixed::replace».image 1 65535 == some ([42,0],[0,13,55,12])

#guard execute checked.«mixed::twice».image 1 9 == some ([42,11],[11,13,55,12])
#guard execute checked.«mixed::twice».image 2 65533 == some ([12,65535],[65535,13,42,55])

end MixedChecks
