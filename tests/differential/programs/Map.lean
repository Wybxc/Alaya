import Svr.Verification.Check
import Svr.DependencyAudit

/-! One client proof, two distinct closure bodies, and a loan framed by
the caller across two indirect calls and a subsequent direct call. -/
set_option maxHeartbeats 180000000
set_option maxRecDepth 16384

namespace MapClient

#svr_clients "../../../examples/target/alaya/clients/map/example.json"

open Svr.Semantics Svr.Logic.Spatial

theorem anyProvider [Model] (i : Image)
    (code : i.body = checked.«map::map_pair».source.body)
    (bound : Svr.Link.Imports i checked.«map::map_pair».slots)
    (space : Svr.Logic.Memory.Enough i) (frame : SpatialProp) :
    Satisfies i ((typedSpec checked.«map::map_pair».spec i.cost).frame fun _ => frame) :=
  (checked.«map::map_pair».spatial i code bound space i.cost (Nat.le_refl _)).frame _


example : checked.«map::map_pair».spec.mode = Svr.Spec.Correctness.total := rfl

run_meta do
  Svr.DependencyAudit.check [``anyProvider]
    [``Svr.Verification.openSpatial, ``Svr.Logic.TypedStatement.call,
     ``Svr.Logic.Spatial.Satisfies.frame] [``Svr.Verification.reuseCFG]
  Alaya.Language.audit [``anyProvider]

end MapClient

namespace MapChecks
open Svr.Semantics

#svr_link "../../../examples/target/alaya/contracts/map/example.json" using MapClient

#guard checked.«map::shift».run 240 (ofFields [11,42]) == .returned (ofFields [11,42])
#guard checked.«map::shift».run 240 (ofFields [4294967295,65535]) ==
  .returned (ofFields [4294967295,65535])
#guard checked.«map::rotate».run 420 (ofFields [4,9,15,73]) == .returned (ofFields [4,9,15,73])
#guard checked.«map::rotate».run 420 (ofFields [9,9,9,0]) == .returned (ofFields [9,9,9,0])

run_meta do
  for (name, actual, foreign) in [
      (``checked.«map::shift».total, ``checked.«map::shift::{closure#0}».provides,
        ``checked.«map::rotate::{closure#0}».provides),
      (``checked.«map::rotate».total, ``checked.«map::rotate::{closure#0}».provides,
        ``checked.«map::shift::{closure#0}».provides)] do
    Svr.DependencyAudit.check [name]
      [``MapClient.checked.«map::map_pair».cfg, ``Svr.Verification.reuseCFG,
       ``Svr.Logic.Provides.refine, ``Svr.Link.CFGCorrect.bind, actual] [foreign]
    Alaya.Language.audit [name]

end MapChecks
