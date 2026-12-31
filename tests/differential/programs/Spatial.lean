import Svr.Verification.Check
import Svr.DependencyAudit
import Alaya.BI.Basis

/-! First check the client against public slots alone. Then link it to
the loop implementation and inspect the actual theorem dependencies. -/

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

namespace WrongApplication

/-- The order of the lemma's arguments matters even though the caller
could prove the local goal automatically and owns both fields. -/
private def reverseArgs (site : Svr.Spec.ProofSite) : Svr.Spec.ProofSite :=
  {site with steps := site.steps.map fun
    | (none,.derive owner name args goal) => (none,.derive owner name args.reverse goal)
    | step => step}

run_cmd do
  let file ← Svr.Verification.readRelative "../../../examples/target/alaya/clients/transfer/example.json"
  let .ok data := Svr.Protocol.Input.decodeClients file | throwError "missing clients"
  let clients := data.clients.map fun c =>
    {c with code := {c.code with proofs := c.code.proofs.map reverseArgs}}
  try
    Lean.Elab.Command.liftTermElabM <| Svr.Verification.compileClients Alaya.BI.profile {data with clients}
    throwError "accepted reversed arguments"
  catch e =>
    unless (← e.toMessageData.toString).contains "does not establish the requested spatial entailment" do
      throw e

end WrongApplication

namespace SpatialClients
run_cmd do
  Svr.Verification.clientsFile Alaya.BI.profile
    "../../../examples/target/alaya/clients/transfer/example.json"

run_meta do
  Svr.DependencyAudit.check [``checked.«transfer::sweep».cfg]
    [``Svr.Logic.TypedStatement.call, ``Svr.Logic.Spatial.Partition.frame,
     ``Svr.Logic.Spatial.Triple.cut, ``Svr.Logic.Spatial.Checkpoint.applyRule,
     ``Alaya.BI.prepare, ``Alaya.BI.resume] [``Svr.Verification.reuseCFG]

end SpatialClients

namespace SpatialChecks
open Svr.Logic.Spatial Svr.Spec Svr.Semantics

run_cmd do
  Svr.Verification.checkFile Alaya.BI.profile
    "../../../examples/target/alaya/contracts/transfer/example.json" (some `SpatialClients)

theorem transferred (s r : Values) (post : checked.«transfer::sweep».spec.contract.post s r) :
    r 0 = s 1 ∧ r 1 = 0 := by
  have h := post.2.2.2
  change True ∧ (r 0 = s 1 ∧ r 1 = 0) at h
  exact h.2

run_meta do
  Svr.DependencyAudit.check [``checked.«transfer::transfer».spatial]
    [``View.declared_eq, ``View.realize, ``View.existsAt_eq,
     ``Checkpoint.establish, ``Checkpoint.applyRule,
     ``Svr.VC.Proves.loop, ``Svr.VC.Invariant.close, ``Svr.VC.Invariant.expose,
     ``Alaya.BI.localCut, ``Alaya.BI.prepare, ``Alaya.BI.resume,
     ``Exposable.expose, ``Exposable.collect] []
  Svr.DependencyAudit.check [``checked.«transfer::sweep».total]
    [``SpatialClients.checked.«transfer::sweep».cfg, ``Svr.Verification.reuseCFG,
     ``checked.«transfer::transfer».provides] []
  Alaya.Language.audit [``transferred, ``checked.«transfer::sweep».total,
    ``checked.«transfer::transfer».spatial]

end SpatialChecks
