import Svr.Verification.Prove

namespace Svr.Verification
open Lean Lean.Elab Alaya Svr.Rust Svr.Semantics Svr.Spec Svr.VC Svr.Link

/-- Keep the public syntax used by inference separate from the checked
relation used by the kernel. -/
structure API where
  spec : Lean.Expr
  layout : Layout
  equations : List Clause
  description : Json

def API.ofSlot (bindings : Clause.Bindings) (slot : Input.Slot) : MetaM API := do
  let spec := mkApp3 (mkConst ``PublicSpec.clauses) (toExpr slot.layout)
    (← Clause.conjunction bindings slot.requires) (← Clause.conjunction bindings slot.ensures)
  return ⟨spec, slot.layout, slot.ensures, slot.description⟩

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

private def scalar : Scalar → Json
  | .num i => toJson ["int", toString i]
  | .slot n => .arr #["slot", toJson n]
  | .bin op a b =>
    let key := match op with
      | .add => "add" | .sub => "sub" | .mul => "mul" | .lt => "lt"
      | .eq => "eq" | .ne => "ne" | .le => "le" | .and => "and" | .or => "or"
    .arr #[.str key, scalar a, scalar b]

private def inferred : Clause → Except String Json
  | .scalar e => .ok (scalar e)
  | .neg p => do return .arr #["not", ← inferred p]
  | .either p q => do return .arr #["or", ← inferred p, ← inferred q]
  | _ => .error "unsupported inferred relation"

private def publicAPI (f : Input.Procedure) (post : List Clause) (spec : Lean.Expr) : MetaM API := do
  let mut desc := f.contract
  if f.ensures.isEmpty then
    let .ok clauses := post.mapM inferred | throwError "cannot reify postcondition"
    desc := desc.setObjVal! "ensures" (toJson clauses)
  return ⟨spec, f.cfg.layout, post, desc⟩

/-- Certify a *client* under public slots. No Image, compiler identity
or proof of a callee is available to the prover in this stage. -/
def certifyClient (basis : Language.Basis) (imports : Imports) (bindings : Clause.Bindings)
    (base : Name) (f : Input.Procedure) (slots : List API)
    (reuse : Option (Name × Input.Slot) := none) (hint : Option Json := none) :
    Term.TermElabM Certified := do
  let src := f.source (slots.map API.layout)
  let plan ← match Plan.build src with
    | .error err => throwError "{err}"
    | .ok plan => pure plan
  let source ← defineChecked (base ++ `source) (toExpr src)
  let body := mkApp (mkConst ``Source.body) source
  let lib ← Meta.mkListLit (mkConst ``PublicSpec) (slots.map API.spec)
  let post := if f.requires.isEmpty && f.ensures.isEmpty then
      Infer.infer (slots.map fun a => (a.layout.outputs.length, a.equations))
        f.cfg.layout.inputs.length plan
    else f.ensures
  let spec ← specification bindings f post
  let slots ← defineChecked (base ++ `slots) lib
  let claimed := fun api => mkApp3 (mkConst ``CFGCorrect) body slots api
  let finish := fun (api : API) (proof : Lean.Expr) (data : Json) (reused : Bool) => do
    let publicSpec ← defineChecked (base ++ `spec) api.spec
    let cfg ← proveChecked (base ++ `cfg) (claimed publicSpec) proof
    Language.audit [cfg.constName!]
    return Certified.mk body lib api cfg plan data reused
  let api ← publicAPI f post spec
  if let some (prior, expected) := reuse then
    unless api.description == expected.description do throwError "changed client postcondition"
    let old := mkConst (prior ++ `source)
    let same ← proveChecked (base ++ `sameSource) (← Meta.mkEq old source) (← Meta.mkEqRefl source)
    let proof := mkApp6 (mkConst ``reuseCFG) old source lib api.spec same (mkConst (prior ++ `cfg))
    return ← finish api proof .null false
  let g ← generate base source lib plan
  let solution ← prove basis imports f spec g hint
  let discharged ← proveChecked (base ++ `discharged)
    (mkApp2 (mkConst ``Discharged) spec g.root.need) solution.proof
  let evidence := mkAppN (mkConst ``Svr.VC.certify)
    #[source, lib, spec, toExpr g.root.rank, g.root.need, ← okRefl (toExpr ()),
      ← Meta.mkEqRefl (toExpr f.cfg.layout), ← Meta.mkEqRefl (toExpr src.body.imports),
      ← okRefl (toExpr (Svr.Logic.roots src.body)), g.root.proof, discharged]
  finish api evidence solution.candidate solution.reused

end Svr.Verification
