import Svr.Verification.Check
import Svr.DependencyAudit
import Alaya.BI.Basis

/-! A client supplies two old values in reverse order. Its provider
requires only the old value at the updated index. The other assertion
must survive both the refinement proof and the physical call. -/
set_option maxRecDepth 24000
set_option maxHeartbeats 200000000
namespace Projection
open Svr.Semantics Svr.Rust Svr.Logic.Spatial Svr.VC
namespace Open
run_cmd Svr.Verification.clientsFile Alaya.BI.profile "target/alaya/clients/projection/lib.json"
end Open
run_cmd do
  Svr.Verification.checkFile Alaya.BI.profile
    "target/alaya/contracts/projection/lib.json" (some `Projection.Open)

private def index (p : Int × Int) := p.2

open Lean in
run_meta do
  let root := ``checked.«projection::invoke».spatial
  Svr.DependencyAudit.check [root]
    [``Open.checked.«projection::abstract_call».cfg, ``checked.«projection::implementation».provides,
     ``Resource.Implements.adapt, ``Executes.adapt, ``Executes.call, ``Executes.store] []
  let deps ← Svr.DependencyAudit.references [root]
  let mut found := false
  for name in deps do
    if !name.isStr || name.getString! != "refines" then continue
    let ty := (← getConstInfo name).type
    unless ty.isAppOfArity ``Resource.Refines 3 do continue
    unless ← Meta.isDefEq ty.appArg! (mkConst ``index) do
      throwError "the required parameter is the second component"
    found := true
  unless found do throwError "the client did not use a checked parameter map"
  Alaya.Language.audit [root]

private def execute : Option (Int × List Int) := do
  let cell := RustType.int ⟨2,2⟩ .u16
  let buffer := RustType.product ⟨8,2⟩ none ((List.range 4).map fun n => (2*n,cell))
  let (xs,h) ← reserveObjects .empty [buffer]
  let t ← storeFields h xs [19,10,23,71]
  let base ← xs[0]?
  let (.returned r,u) := checked.«projection::invoke».image.runIn 300 t [base] (ofFields [4,2,1,5])
    | none
  return (r 0,← loadFields u xs)

#guard execute == some (23,[19,10,5,71])
end Projection
