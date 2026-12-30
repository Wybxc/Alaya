import Svr.Verification.Check
import Svr.DependencyAudit
import Alaya.BI.Basis

/-! The explicit proof at a Rust location must be checked even when
integer automation can establish the underlying goal on its own. -/
set_option maxHeartbeats 120000000
set_option maxRecDepth 16384

namespace LocalChecks
run_cmd do
  Svr.Verification.checkFile Alaya.BI.profile
    "../../../examples/target/alaya/contracts/inline_proofs/example.json" none

run_meta do
  Svr.DependencyAudit.check [``checked.«inline_proofs::advance».total]
    [``Svr.VC.applyGiven, ``Alaya.Language.Standard.nextBound,
     ``Alaya.Proof.Catalog.intAddZero, ``Alaya.BI.swap,
     ``Svr.Logic.Spatial.Checkpoint.applyRule] []
  Alaya.Language.audit [``checked.«inline_proofs::advance».total]

end LocalChecks

namespace WrongSnapshot

private def substituteField (site : Svr.Spec.ProofSite) : Svr.Spec.ProofSite :=
  {site with steps := site.steps.map fun
    | (p,.lemma owner name [_] hs) =>
        (p,.lemma owner name [.read ⟨1,[.deref,.field 1]⟩] hs)
    | step => step}

run_cmd do
  let file ← Svr.Verification.readRelative "../../../examples/target/alaya/contracts/inline_proofs/example.json"
  let .ok bundle := Svr.Protocol.Input.decode file | throwError "missing program"
  let functions := bundle.functions.map fun f =>
    {f with proofs := f.proofs.map substituteField}
  try
    discard <| Lean.Elab.Command.liftTermElabM <|
      Svr.Verification.verify Alaya.BI.profile {bundle with functions}
    throwError "accepted a proof about an unrelated field"
  catch e =>
    unless (← e.toMessageData.toString).contains "does not prove this local claim" do throw e

end WrongSnapshot
