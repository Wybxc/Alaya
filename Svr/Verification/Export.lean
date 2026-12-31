import Svr.Verification.Link
import Svr.Logic.Program.Implementation
import Svr.Logic.Program.Progress
import Svr.Logic.MutRef.View

namespace Svr.Verification
open Lean Alaya Svr.Semantics Svr.Logic Svr.Logic.Spatial Svr.Spec

/-- Export only after the provider has been closed over real images.
The total theorem is explicitly derived from the spatial theorem. -/
def exportProvider (base : Name) (p : Provider) : MetaM Unit := do
  let api := mkConst (base ++ `spec)
  let run ← defineChecked (base ++ `run) (mkApp (mkConst ``Image.run) p.image)
  let bytes ← defineChecked (base ++ `runBytes) (mkApp (mkConst ``Image.runBytes) p.image)
  let spatial ← proveChecked (base ++ `spatial)
    (mkApp2 (mkConst ``SpatialTheorem) p.image api)
    (mkApp3 (mkConst ``spatialTheorem) p.image api p.provides)
  let frame ← proveChecked (base ++ `framed)
    (mkApp2 (mkConst ``FrameTheorem) p.image api)
    (mkApp3 (mkConst ``frameTheorem) p.image api p.provides)
  let safety ← proveChecked (base ++ `safe)
    (mkApp2 (mkConst ``Safe) p.image api)
    (mkApp3 (mkConst ``safe) p.image api frame)
  let runSafe ← proveChecked (base ++ `runSafe)
    (mkApp2 (mkConst ``RunsSafely) p.image api)
    (mkApp4 (mkConst ``runsSafely) p.image api safety frame)
  let bytesSafe ← proveChecked (base ++ `runBytesSafe)
    (mkApp2 (mkConst ``RunsBytesSafely) p.image api)
    (mkApp4 (mkConst ``Provides.runsBytesSafely) p.image api p.provides runSafe)
  Language.audit [spatial.constName!,frame.constName!,safety.constName!,runSafe.constName!,bytesSafe.constName!]
  if p.api.mode = .partial then return
  let proved ← Meta.mkEqRefl (toExpr Correctness.total)
  let valid ← proveChecked (base ++ `valid)
    (← Meta.mkAppM ``Contract.Valid #[mkApp (mkConst ``PublicSpec.contract) api])
    (mkApp4 (mkConst ``Provides.valid) p.image api p.provides proved)
  let impl ← proveChecked (base ++ `implements)
    (mkApp2 (mkConst ``Implements) run api)
    (mkApp4 (mkConst ``Provides.implements) p.image api p.provides proved)
  let implBytes ← proveChecked (base ++ `implementsBytes)
    (mkApp2 (mkConst ``ImplementsBytes) bytes api)
    (mkApp4 (mkConst ``Provides.implementsBytes) p.image api p.provides proved)
  let totality ← proveChecked (base ++ `total)
    (mkApp2 (mkConst ``Total) p.image api)
    (mkApp4 (mkConst ``total) p.image api frame proved)
  if p.api.signature.returnsRef then
    let [ty] := p.api.signature.result.target.scalars | throwError "expected a scalar loan result"
    let abi := mkApp2 (mkConst ``ReturnedView) (mkApp (mkConst ``PublicSpec.signature) api) (toExpr ty)
    let view := mkAppN (mkConst ``returnedView) #[p.image, api, toExpr ty, p.provides, proved,
      ← Meta.mkDecideProof abi]
    let proof ← proveChecked (base ++ `view) (← Meta.inferType view) view
    Language.audit [proof.constName!]
  Language.audit [valid.constName!, impl.constName!, implBytes.constName!, totality.constName!]

/-- Project the newly certified graph onto its public evidence. -/
def receipt (f : Svr.Protocol.Input.Item) (plan : Array VC.Row) (result : Json) (imports : List Json) :
    Svr.Protocol.Certificate :=
  let rows := plan.map fun row =>
    let pc := row.site.control.pc
    Svr.Protocol.PlanRow.mk pc.block pc.statement row.rank row.children
  ⟨f.requested, f.source.getObjValD "decreases", f.identity, f.imports, imports, result, rows⟩

end Svr.Verification
