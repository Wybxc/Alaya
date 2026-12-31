import Svr.Verification.Check
import Svr.DependencyAudit
import Alaya.BI.Basis

/-! An indefinitely retained mutable loan. The client checks its
ordinary return path and delegates to a function returning `!`. -/
namespace ServiceChecks
open Noel Svr.Semantics Svr.Rust Svr.Logic.Spatial Svr.VC
open Alaya.BI (emptyFact sep)
open Svr.Verification.Assertions (Realizes)
set_option maxHeartbeats 80000000

namespace Clients
run_cmd do
  Svr.Verification.clientsFile Alaya.BI.profile
    "../../../examples/target/alaya/clients/serve/example.json"
end Clients

run_cmd do
  Svr.Verification.checkFile Alaya.BI.profile
    "../../../examples/target/alaya/contracts/serve/example.json" (some `ServiceChecks.Clients)

private def ready {A : Type} (b : BI A) (cell : Cells A) (s : Values) :=
  sep b (emptyFact b (0 < s 0)) (cell 0 0 0)

def service : Resource.Contract := fun _ b =>
  ⟨ready b, fun cell s _ => ready b cell s⟩

theorem serve : Realizes checked.«serve::serve».image service .partial :=
  checked.«serve::serve».spatial

def entry : Resource.Contract := fun _ b =>
  ⟨fun cell s => sep b (emptyFact b True) (ready b cell s),
   fun cell s r => sep b (emptyFact b ((bit (s 1 = 0) = 1 ∧ bit (r 0 = 0) = 1) ∧ True))
     (ready b cell s)⟩

theorem readOrServe :
    Realizes checked.«serve::read_or_serve».image entry .partial :=
  checked.«serve::read_or_serve».spatial

run_meta do
  Svr.DependencyAudit.check [``serve] [``Executes.store] []
  Svr.DependencyAudit.check [``Clients.checked.«serve::read_or_serve».cfg]
    [``Resource.calling] [``checked.«serve::serve».provides]
  Svr.DependencyAudit.check [``readOrServe]
    [``checked.«serve::serve».provides, ``Executes.call, ``Executes.load] []
  Alaya.Language.audit [``serve, ``readOrServe]

#guard checked.«serve::serve».image.body.cfg.signature.resultChoices == some []

private def execute (mode : Int) (steps : Nat) : Option (Result × List Int) := do
  let cell := RustType.int ⟨2,2⟩ .u16
  let (xs,h) ← reserveObjects .empty [cell,cell]
  let t ← storeFields h xs [0,73]
  let base ← xs[0]?
  let (r,u) := checked.«serve::read_or_serve».image.runIn steps t [base] (ofFields [1,mode])
  return (r,← loadFields u xs)

#guard execute 0 200 == some (.returned (ofFields [0]),[0,73])
#guard (execute 1 200).any fun (r,v) => r == .timeout && v[1]? == some 73

end ServiceChecks
