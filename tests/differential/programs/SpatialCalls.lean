import Svr.Verification.Check
import Svr.DependencyAudit
import Alaya.BI.Basis

set_option maxRecDepth 24000
set_option maxHeartbeats 150000000
namespace Packages
open Noel Svr.Semantics Svr.Rust Svr.VC

/-! No definition of the imported Rust operation is in the client input. -/
namespace Abstract
run_cmd Svr.Verification.clientsFile Alaya.BI.profile "target/alaya/clients/update/lib.json"
run_meta do
  let env ← Lean.getEnv
  if env.contains `Packages.Abstract.checked.«storage::put».source then
    throwError "a provider body leaked into the open client"
end Abstract

run_cmd do
  Svr.Verification.checkFile Alaya.BI.profile "target/alaya/contracts/update/lib.json"
    (some `Packages.Abstract)
run_meta do
  let env ← Lean.getEnv
  if env.contains `Packages.checked.«update::twice».discharged then
    throwError "linked by reproving the client"
  Svr.DependencyAudit.check [``checked.«update::twice».spatial]
    [``Abstract.checked.«update::twice».cfg,``checked.«storage::put».provides,
     ``Svr.VC.Resource.calling,``Svr.Logic.Spatial.Executes.call,``Alaya.BI.prepare,``Alaya.BI.resume] []
  Svr.DependencyAudit.check [``Abstract.checked.«update::twice».cfg]
    [``Svr.VC.Resource.calling]
    [``checked.«storage::put».cfg,``checked.«storage::put».provides]
  Alaya.Language.audit [``checked.«update::twice».spatial]

def expected (first other : Int) : Resource.Contract :=
  fun _ b =>
    ⟨fun cell seed =>
      Alaya.BI.sep b (Alaya.BI.emptyFact b (0 ≤ seed 1 ∧ seed 1 < seed 0))
        (Alaya.BI.sep b (cell 0 (seed 2) other) (cell 0 (seed 1) first)),
     fun cell seed out =>
      Alaya.BI.sep b (Alaya.BI.emptyFact b (out 0 = first))
        (Alaya.BI.sep b (cell 0 (seed 1) (seed 4)) (cell 0 (seed 2) other))⟩

theorem checkedContract (first other : Int) :
    Svr.Verification.Assertions.Realizes checked.«update::twice».image (expected first other) :=
  checked.«update::twice».spatial first other

private def execute (i j : Int) : Option (Int × List Int) := do
  let cell := RustType.int ⟨2,2⟩ .u16
  let buffer := RustType.product ⟨10,2⟩ none ((List.range 5).map fun n => (2*n,cell))
  let (xs,h) ← reserveObjects .empty [buffer]
  let t ← storeFields h xs [77,2,8,42,88]
  let base ← xs[1]?
  let (.returned r,u) := checked.«update::twice».image.runIn 160 t [base] (ofFields [3,i,j,12,27])
    | none
  return (r 0,← loadFields u xs)

#guard execute 1 2 == some (8,[77,2,27,42,88])
#guard execute 2 0 == some (42,[77,2,8,27,88])
#guard execute 3 1 == none

end Packages
