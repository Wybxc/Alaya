import Svr.Verification.Prove
import Svr.Verification.Interference
import Svr.Verification.Mode
import Svr.Logic.Program.Contract

namespace Svr.Verification
open Svr.Protocol
open Lean Lean.Elab Alaya Svr.Rust Svr.Semantics Svr.Spec Svr.VC Svr.Link

/-- Keep the public syntax used by inference separate from the checked
relation used by the kernel. -/
structure API where
  mode : Correctness
  spec : Lean.Expr
  signature : Svr.Rust.Signature
  assumptions : List Clause
  equations : List Clause
  description : Json

def API.ofSlot (bindings : Clause.Bindings) (slot : Input.Slot) : MetaM API := do
  if slot.spatial then throwError "expected a field contract"
  let spec ← specification bindings slot.signature slot.requires slot.ensures slot.mode
  return ⟨slot.mode, spec, slot.signature, slot.requires, postconditions slot.signature slot.ensures, slot.description⟩

/-- Open clients have conditional spatial theorems for every image whose
actual call targets implement the declared slots. No function address,
particular provider body or choice of heap appears in the hypotheses. -/
def OpenSpatial (body : Body) (lib : Interface) (spec : PublicSpec) : Prop :=
  ∀ i : Image, i.body = body → Svr.Link.Imports i lib → Svr.Logic.Memory.Enough i →
    Svr.Logic.Spatial.SpatialTheorem i spec

theorem openSpatial {body : Body} {lib : Interface} {spec : PublicSpec}
    (proof : CFGCorrect body lib spec) : OpenSpatial body lib spec :=
  fun i same available capacity =>
    Svr.Logic.Spatial.spatialTheorem (proof i same available capacity)

structure Certified where
  body : Lean.Expr
  lib : Lean.Expr
  api : API
  cfg : Lean.Expr
  plan : Plan
  candidate : Json
  reused : Bool

/-- Transport a compiled proof along equality of the entire source,
including proof scripts. Both the interface and the result specification
must match the original theorem in the kernel. -/
theorem reuseCFG (old current : Source) (lib : Interface) (api : PublicSpec)
    (same : old = current) (checked : CFGCorrect old.body lib api) :
    CFGCorrect current.body lib api :=
  same ▸ checked

def publicAPI (mode : Correctness) (f : Input.Procedure) (post : List Clause) (spec : Lean.Expr) : MetaM API := do
  let inferred := if f.ensures.isEmpty then some post else none
  let .ok desc := publicDescription f.contract inferred | throwError "cannot reify postcondition"
  return ⟨mode, spec, f.cfg.signature, f.requires, postconditions f.cfg.signature post, guarantee desc mode⟩

/-- Certify a *client* under public slots. No Image, compiler identity
or proof of a callee is available to the prover in this stage. -/
private def certifyIn (mode : Correctness) (basis : Language.Basis) (imports : Imports) (bindings : Clause.Bindings)
    (base : Name) (f : Input.Procedure) (slots : List API)
    (reuse : Option (Name × Input.Slot) := none) (hint : Option Json := none) :
    Term.TermElabM Certified := do
  let src : Source := ⟨⟨f.cfg, slots.map API.signature⟩, f.loans, f.proofs⟩
  let plan ← match Plan.build src mode with
    | .error err => throwError "{err}"
    | .ok plan => pure plan
  let source ← defineChecked (base ++ `source) (toExpr src)
  workerRows source src plan
  let body := mkApp (mkConst ``Source.body) source
  let lib ← Meta.mkListLit (mkConst ``PublicSpec) (slots.map API.spec)
  let post := if f.requires.isEmpty && f.ensures.isEmpty then
      Infer.infer (slots.map fun a => (a.signature, a.equations))
        f.cfg.signature plan
    else f.ensures
  let spec ← specification bindings f.cfg.signature f.requires post mode
  let weakened := slots.any (·.mode == .partial)
  let slots ← defineChecked (base ++ `slots) lib
  let claimed := fun api => mkApp3 (mkConst ``CFGCorrect) body slots api
  let finish := fun (api : API) (proof : Lean.Expr) (data : Json) (reused : Bool) => do
    let publicSpec ← defineChecked (base ++ `spec) api.spec
    let cfg ← proveChecked (base ++ `cfg) (claimed publicSpec) proof
    if !f.operations.isEmpty then
      let openProof ← proveChecked (base ++ `spatial)
        (mkApp3 (mkConst ``OpenSpatial) body slots publicSpec) (← Meta.mkAppM ``openSpatial #[cfg])
      Language.audit [openProof.constName!]
    Language.audit [cfg.constName!]
    return Certified.mk body lib api cfg plan data reused
  let api ← publicAPI mode f post spec
  if let some (prior, expected) := reuse then
    unless api.description == expected.description do throwError "changed client postcondition"
    let old := mkConst (prior ++ `source)
    let same ← proveChecked (base ++ `sameSource) (← Meta.mkEq old source) (← Meta.mkEqRefl source)
    let proof := mkApp6 (mkConst ``reuseCFG) old source lib api.spec same (mkConst (prior ++ `cfg))
    return ← finish api proof .null false
  let g ← generate imports base source lib src.body plan mode
  let solution ← try prove basis imports f spec g hint catch e =>
    if mode = .total then
      if let some r := plan.rows.find? (fun row => row.loop.any (·.rank.isNone)) then
        throwError "cannot establish termination at {r.site.control.pc}, supply a decreasing measure or prove the back edge unreachable\n{e.toMessageData}"
      if weakened then
        throwError "a reachable call may have only partial correctness\n{e.toMessageData}"
    throw e
  let discharged ← proveChecked (base ++ `discharged)
    (mkApp2 (mkConst ``Discharged) spec g.root.need) solution.proof
  let evidence := mkAppN (mkConst ``Svr.VC.certify)
    #[source, lib, spec, g.root.need, ← okRefl (toExpr ()),
      ← Meta.mkEqRefl (toExpr f.cfg.signature), ← Meta.mkEqRefl (toExpr src.body.imports),
      ← okRefl (toExpr (Svr.Logic.roots src.body)),
      g.root.proof, discharged]
  finish api evidence solution.candidate solution.reused

def certifyClient (basis : Language.Basis) (imports : Imports) (bindings : Clause.Bindings)
    (base : Name) (f : Input.Procedure) (slots : List API)
    (reuse : Option (Name × Input.Slot) := none) (hint : Option Json := none) :
    Term.TermElabM Certified :=
  establishMode f reuse fun mode => certifyIn mode basis imports bindings base f slots reuse hint

end Svr.Verification
