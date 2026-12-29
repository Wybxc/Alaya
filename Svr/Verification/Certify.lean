import Svr.Verification.Prove

namespace Svr.Verification
open Lean Lean.Elab Alaya Svr.Rust Svr.Semantics Svr.Spec Svr.VC Svr.Link

/-- Keep the public syntax used by inference separate from the checked
relation used by the kernel. No private postcondition crosses a view slot. -/
structure API where
  spec : Lean.Expr
  layout : Layout
  equations : List Clause
  description : Json

def API.ofSlot (bindings : Clause.Bindings) (slot : Input.Slot) : MetaM API := do
  let spec ← match slot.view with
    | some policy => do
      let [ty, _] := slot.layout.inputs | throwError "expected a pair"
      let [root] := slot.layout.roots | throwError "expected a single owner"
      pure (mkApp3 (mkConst ``selector) (toExpr ty) (toExpr root.holder) (toExpr policy))
    | none => do
      pure (mkApp3 (mkConst ``PublicSpec.clauses) (toExpr slot.layout)
        (← Clause.conjunction bindings slot.requires) (← Clause.conjunction bindings slot.ensures))
  return ⟨spec, slot.layout, slot.ensures, slot.description⟩

structure Certified where
  body : Lean.Expr
  lib : Lean.Expr
  api : API
  cfg : Lean.Expr
  plan : Plan

theorem refineCFG {b : Body} {lib : Interface} {impl api : PublicSpec}
    (proof : CFGCorrect b lib impl) (implication : Refines impl api) : CFGCorrect b lib api :=
  fun id images linked => (proof id images linked).refine implication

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

private def publicAPI (f : Input.Procedure) (post : List Clause) (spec : Lean.Expr)
    (choice : Option Selection) : MetaM API := do
  let mut desc := f.contract
  if let some view := choice then
    let name := if view == .first then "first" else "maximum"
    desc := desc.setObjVal! "view" (.str name)
  else if f.ensures.isEmpty then
    let .ok clauses := post.mapM inferred | throwError "cannot reify postcondition"
    desc := desc.setObjVal! "ensures" (toJson clauses)
  return ⟨spec, f.cfg.layout, if choice.isSome then [] else post, desc⟩

/-- Certify a *client* under public slots. No Image, compiler identity
or proof of a callee is available to the prover in this stage. -/
def certifyClient (basis : Language.Basis) (imports : Imports) (bindings : Clause.Bindings)
    (base : Name) (f : Input.Procedure) (slots : List API)
    (reuse : Option (Name × Input.Slot) := none) : Term.TermElabM Certified := do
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
  let finish := fun (api : API) (proof : Lean.Expr) => do
    let publicSpec ← defineChecked (base ++ `spec) api.spec
    let cfg ← proveChecked (base ++ `cfg) (claimed publicSpec) proof
    Language.audit [cfg.constName!]
    return Certified.mk body lib api cfg plan
  if let some (prior, expected) := reuse then
    let offered ← if expected.view.isSome then
        pure (← API.ofSlot bindings expected).spec
      else pure spec
    let api ← publicAPI f post offered expected.view
    unless api.description == expected.description do throwError "changed client postcondition"
    let old := mkConst (prior ++ `source)
    let same ← proveChecked (base ++ `sameSource) (← Meta.mkEq old source) (← Meta.mkEqRefl source)
    let proof := mkApp6 (mkConst ``reuseCFG) old source lib api.spec same (mkConst (prior ++ `cfg))
    return ← finish api proof
  let g ← generate base source lib plan
  let discharged ← proveChecked (base ++ `discharged)
    (mkApp2 (mkConst ``Discharged) spec g.root.need) (← prove basis imports f spec g)
  let evidence := mkAppN (mkConst ``Svr.VC.certify)
    #[source, lib, spec, toExpr g.root.rank, g.root.need, ← okRefl (toExpr ()),
      ← Meta.mkEqRefl (toExpr f.cfg.layout), ← Meta.mkEqRefl (toExpr src.body.imports),
      ← okRefl (toExpr (Svr.Logic.roots src.body)), g.root.proof, discharged]
  let (api, proof) ← match ← refineView f plan spec with
    | none => pure (← publicAPI f post spec none, evidence)
    | some (choice, view, implication) => do
      let original ← proveChecked (base ++ `privateCFG) (claimed spec) evidence
      let h ← proveChecked (base ++ `refinement) (mkApp2 (mkConst ``Refines) spec view) implication
      pure (← publicAPI f post view (some choice),
        mkApp6 (mkConst ``refineCFG) body lib spec view original h)
  finish api proof

end Svr.Verification
