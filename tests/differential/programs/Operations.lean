import Svr.Verification.Check
import Svr.DependencyAudit
import Alaya.BI.Basis

/-! One open CFG proof. Two independent bindings with different outcomes.
Check the compiled client's statement without any implementation in scope. -/
set_option maxHeartbeats 180000000
set_option maxRecDepth 16384

namespace OperationClient

run_cmd do
  Svr.Verification.clientsFile Alaya.BI.profile
    "../../../examples/target/alaya/clients/operations/example.json"

open Svr.Semantics Svr.Logic.Spatial

theorem anyProvider [Model] (i : Image)
    (code : i.body = checked.«operations::twice».source.body)
    (bound : Svr.Link.Imports i checked.«operations::twice».slots)
    (space : Svr.Logic.Memory.Enough i) (frame : SpatialProp) :
    Satisfies i ((typedSpec checked.«operations::twice».spec i.cost).frame fun _ => frame) :=
  (checked.«operations::twice».spatial i code bound space i.cost (Nat.le_refl _)).frame _

run_meta do
  Svr.DependencyAudit.check [``anyProvider]
    [``Svr.Verification.openSpatial, ``Svr.Logic.TypedStatement.call,
     ``Svr.Logic.Spatial.Satisfies.frame, ``Alaya.BI.applySpec,
     ``Svr.Logic.Spatial.Partition.frame] [``Svr.Verification.reuseCFG]
  Alaya.Language.audit [``anyProvider]

end OperationClient

namespace OperationChecks

run_cmd do
  Svr.Verification.checkFile Alaya.BI.profile
    "../../../examples/target/alaya/contracts/operations/example.json" (some `OperationClient)

open Svr.Semantics

#guard checked.«operations::try_twice».run 200 (ofFields [254,37]) == .returned (ofFields [1,255,37])
#guard checked.«operations::try_twice».run 200 (ofFields [0,37]) == .returned (ofFields [2,2,37])
#guard checked.«operations::refuse».run 200 (ofFields [0]) == .returned (ofFields [0,0])

run_meta do
  for (name, actual, foreign) in [
      (``checked.«operations::try_twice».total, ``checked.«operations::tick».provides,
        ``checked.«operations::skip».provides),
      (``checked.«operations::refuse».total, ``checked.«operations::skip».provides,
        ``checked.«operations::tick».provides)] do
    Svr.DependencyAudit.check [name]
      [``OperationClient.checked.«operations::twice».cfg, ``Svr.Verification.reuseCFG,
       ``Svr.Logic.Provides.refine, ``Svr.Link.CFGCorrect.bind, actual] [foreign]
    Alaya.Language.audit [name]

end OperationChecks
