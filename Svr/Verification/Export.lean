import Svr.Verification.Link
import Svr.Logic.View

namespace Svr.Verification
open Lean Alaya Svr.Semantics Svr.Link Svr.Logic.Spatial Svr.Spec

/-- Export only after the provider has been closed over real images.
The total theorem is explicitly derived from the spatial theorem. -/
def exportProvider (base : Name) (p : Provider) : MetaM Unit := do
  let api := mkConst (base ++ `spec)
  let run ← defineChecked (base ++ `run) (mkApp (mkConst ``Image.run) p.image)
  let valid ← proveChecked (base ++ `valid)
    (← Meta.mkAppM ``Contract.Valid #[mkApp (mkConst ``PublicSpec.contract) api])
    (mkApp3 (mkConst ``Provides.valid) p.image api p.provides)
  let impl ← proveChecked (base ++ `implements)
    (mkApp2 (mkConst ``Implements) run api)
    (mkApp3 (mkConst ``Provides.implements) p.image api p.provides)
  let frame ← proveChecked (base ++ `framed)
    (mkApp2 (mkConst ``FrameTheorem) p.image api)
    (mkApp3 (mkConst ``frameTheorem) p.image api p.provides)
  let totality ← proveChecked (base ++ `total)
    (mkApp2 (mkConst ``Total) p.image api)
    (mkApp3 (mkConst ``total) p.image api frame)
  if p.api.layout.returnsRef then
    let some ty := p.api.layout.outputs[1]? | throwError "missing returned owner"
    let abi := mkApp2 (mkConst ``ReturnedView) (mkApp (mkConst ``PublicSpec.layout) api) (toExpr ty)
    let view := mkAppN (mkConst ``returnedView) #[p.image, api, toExpr ty, p.provides,
      ← Meta.mkDecideProof abi]
    let proof ← proveChecked (base ++ `view) (← Meta.inferType view) view
    Language.audit [proof.constName!]
  Language.audit [valid.constName!, impl.constName!, frame.constName!, totality.constName!]

/-- Save the exact public interfaces and slot bindings, plus the row
indices needed to cross-check the plan. Replay reconstructs every row
from the graph and checks the equality premises again in the kernel. -/
def receipt (f : Input.Item) (c : Certified) (imports : List API) : Json :=
  let rows := c.plan.rows.map fun row =>
    let pc := row.site.control.pc
    Json.arr #[toJson pc.block, toJson pc.statement, toJson row.rank, toJson row.children]
  Json.mkObj [("identity", .str f.identity), ("imports", toJson f.imports),
    ("slots", toJson (imports.map API.description)), ("public", c.api.description),
    ("plan", .arr rows)]

end Svr.Verification
