import Svr.Verification.Check
import Svr.DependencyAudit
import Alaya.BI.Basis

/-! The two inputs to read_pair can project from a single base. The
caller must still supply two cells, and gets both of them back. -/
namespace SharedSlices
open Svr.Semantics Svr.Rust Svr.Logic.Spatial Svr.VC
set_option maxRecDepth 24000
set_option maxHeartbeats 220000000

namespace Clients
run_cmd do
  Svr.Verification.clientsFile Alaya.BI.profile
    "../../../examples/target/alaya/clients/shared_slices/example.json"
end Clients

run_cmd do
  Svr.Verification.checkFile Alaya.BI.profile
    "../../../examples/target/alaya/contracts/shared_slices/example.json" (some `SharedSlices.Clients)

def exchangeSpec (x y : Int) : Resource.Contract :=
  fun _ b =>
    ⟨fun cell s => Alaya.BI.sep b
       (Alaya.BI.emptyFact b ((bit (s 1 < s 0) = 1 ∧ bit (s 2 < s 0) = 1) ∧ True))
       (Alaya.BI.sep b (cell 0 (s 1) x) (cell 0 (s 2) y)),
     fun cell s _ => Alaya.BI.sep b (Alaya.BI.emptyFact b True)
       (Alaya.BI.sep b (cell 0 (s 1) y) (cell 0 (s 2) x))⟩

theorem exchange (x y : Int) :
    Svr.Verification.Assertions.Realizes checked.«shared_slices::exchange».image (exchangeSpec x y) :=
  checked.«shared_slices::exchange».spatial x y

run_meta do
  Svr.DependencyAudit.check [``exchange]
    [``Clients.checked.«shared_slices::exchange».cfg, ``Resource.calling,
     ``checked.«shared_slices::read_pair».provides, ``Executes.load, ``Executes.store,
     ``Executes.call, ``projectCells_eq] []
  Alaya.Language.audit [``exchange, ``checked.«shared_slices::read».spatial]

private def execute (image : Image) (i j : Int) : Option (List Int × List Int) := do
  let element := RustType.int ⟨2,2⟩ .u16
  let buffer := RustType.product ⟨8,2⟩ none ((List.range 4).map fun k => (2*k,element))
  let (xs,h) ← reserveObjects .empty [buffer]
  let t ← storeFields h xs [19,10,23,71]
  let base ← xs[0]?
  let (.returned r,u) := image.runIn 400 t [base] (ofFields [4,i,j]) | none
  return (r.data,← loadFields u xs)

#guard execute checked.«shared_slices::read».image 2 0 == some ([23,19],[19,10,23,71])
#guard execute checked.«shared_slices::exchange».image 0 2 == some ([],[23,10,19,71])
#guard execute checked.«shared_slices::exchange».image 3 1 == some ([],[19,71,23,10])
#guard execute checked.«shared_slices::exchange».image 0 4 == none

end SharedSlices
