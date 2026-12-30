import Svr.Verification.Check
import Svr.DependencyAudit
import Alaya.BI.Basis

/-! The abstract operation is quantified before the provider is linked.
Replaying the program uses the open proof and checks the provider's stronger
postcondition against the requested one. -/
set_option maxRecDepth 24000
set_option maxHeartbeats 200000000

namespace Replacement
open Svr.Semantics Svr.Rust Svr.Logic.Spatial Svr.VC
namespace Clients
run_cmd do
  Svr.Verification.clientsFile Alaya.BI.profile
    "../../../examples/target/alaya/clients/replace/example.json"
end Clients

run_cmd do
  Svr.Verification.checkFile Alaya.BI.profile
    "../../../examples/target/alaya/contracts/replace/example.json" (some `Replacement.Clients)
run_meta do
  Svr.DependencyAudit.check [``Clients.checked.«replace::exchange_by».spatial]
    [``Svr.Verification.Assertions.openSpatial, ``Resource.calling,
     ``Alaya.BI.prepare, ``Alaya.BI.ofEq] [``checked.«replace::replace».cfg]
  Svr.DependencyAudit.check [``checked.«replace::exchange».spatial]
    [``Clients.checked.«replace::exchange_by».cfg, ``Clients.checked.«replace::exchange».cfg,
     ``checked.«replace::replace».provides, ``Resource.Implements.adapt, ``Executes.adapt,
     ``Executes.call, ``Executes.store, ``Alaya.BI.resume] []
  Alaya.Language.audit [``Clients.checked.«replace::exchange_by».spatial, ``checked.«replace::exchange».spatial]

private def execute (x y : Int) : Option (Int × List Int) := do
  let cell := RustType.int ⟨2,2⟩ .u16
  let buffer := RustType.product ⟨8,2⟩ none ((List.range 4).map fun n => (2*n,cell))
  let (xs,h) ← reserveObjects .empty [buffer]
  let t ← storeFields h xs [19,10,23,71]
  let base ← xs[0]?
  let (.returned r,u) := checked.«replace::exchange».image.runIn 300 t [base] (ofFields [4,x,y])
    | none
  return (r 0,← loadFields u xs)

#guard execute 0 2 == some (19,[23,10,19,71])
#guard execute 3 1 == some (71,[19,71,23,10])
#guard execute 4 1 == none
end Replacement
