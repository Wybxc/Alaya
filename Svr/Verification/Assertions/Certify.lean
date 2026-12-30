import Svr.Verification.Assertions.Solve
import Svr.Verification.Binding
import Svr.Protocol
import Svr.Semantics.ABI

/-! A user assertion has its own public contract. Retain the universal
theorem and export a general FunctionSpec for the actual linked image. -/
namespace Svr.Verification.Assertions
open Lean Svr.Protocol Svr.Rust Svr.Semantics Svr.Logic Svr.Logic.Spatial Svr.VC

private def preservation (t : Task) (ctx : Context) (h : Header) : MetaM Expr := do
  let some row := t.graph.rows[h.index]? | throwError "missing header"
  Meta.withLocalDeclD `state (mkConst ``Values) fun s =>
  Meta.withLocalDeclD `w (ghostType h.vars) fun w => do
    let env := vals s
    let here ← extend ctx (project w h.vars)
    let slots ← row.site.control.storage.initialized.mapM fun i => do
      let some ty := t.graph.code.body.fields[i]? | throwError "unknown initialized slot"
      return (ty,env i)
    let fixed := (← stable t here h env)
    Meta.withLocalDeclD `initialized (bounds slots) fun valid =>
    Meta.withLocalDeclD `preserved fixed fun fixed => do
      let rank ← measure t here env h.rank
      try
        let proof ← discharge t here env h.index h.inv h.rules (some rank)
        Meta.mkLambdaFVars #[s,w,valid,fixed] proof
      catch ex =>
        throwError "at loop {row.site.control.pc}, preservation or exit failed\n{ex.toMessageData}"

private def solution (t : Task) (vars : Bindings) : MetaM Expr :=
  withContext vars fun c => do
    let inputs := t.sig.inputs.zipIdx.map (fun (ty,i) => (ty,vals c.seed i))
    Meta.withLocalDeclD `accepted (bounds inputs) fun h => do
      let entry ← try
        discharge t c (c.input t.sig) (t.graph.rows.size-1) t.pre t.graph.contract.rules none
      catch ex =>
        throwError "from the spatial precondition\n{ex.toMessageData}"
      let mut rest := mkConst ``True.intro
      for header in t.headers.reverse do
        let step ← preservation t c header
        rest ← Meta.mkAppM ``And.intro #[step,rest]
      let proof ← Meta.mkAppM ``And.intro #[entry,rest]
      Meta.mkLambdaFVars #[c.carrier,c.bi,c.cells,c.seed,h] proof

structure Certified where
  body : Expr
  vars : Bindings
  api : Expr
  proof : Expr
  rows : Array Row
  slot : Slot
  lib : Expr

def certify (basis : Alaya.Language.Basis) (imports : Imports) (base : Name)
    (f : Input.Procedure) (slots : List Slot := []) : MetaM Certified := do
  unless f.requires.isEmpty && f.ensures.isEmpty && f.uses.isEmpty && f.operations.isEmpty do
    throwError "put all assertions and rules in the spatial specification"
  let src : Source := ⟨⟨f.cfg,slots.map Slot.signature⟩,f.loans,f.proofs⟩
  let g ← graph base src slots
  let t ← bind g (← library basis imports base g)
  let (api,checked) ← withBindings t.vars fun vars => do
    let xs := (vars.map Prod.snd).toArray
    let spec ← contract t.lib t.sig t.pre t.post vars
    let api ← defineChecked (base ++ `spec) (← Meta.mkLambdaFVars xs spec)
    let plan ← defineChecked (base ++ `derivation) (← Meta.mkLambdaFVars xs (← derivation t vars))
    let p := mkAppN plan xs
    let instanceSpec := mkAppN api xs
    let obligations := mkApp3 (mkConst ``Resource.Obligations) g.source p instanceSpec
    let evidence ← solution t vars
    let deriv ← proveChecked (base ++ `discharged) (← Meta.mkForallFVars xs obligations)
      (← Meta.mkLambdaFVars xs evidence)
    let cert := mkAppN (mkConst ``Resource.certify)
      #[g.source,p,instanceSpec,← okRefl (toExpr ()),← okRefl (toExpr (roots src.body)),mkAppN deriv xs]
    let checked ← proveChecked (base ++ `cfg)
      (← Meta.mkForallFVars xs (mkApp3 (mkConst ``Resource.Correct) g.body g.lib instanceSpec))
      (← Meta.mkLambdaFVars xs cert)
    Alaya.Language.audit [checked.constName!]
    return (api,checked)
  let ty := ghostType t.vars
  let family ← Meta.withLocalDeclD `index ty fun w =>
    Meta.mkLambdaFVars #[w] (mkAppN api ((project w t.vars).map Prod.snd).toArray)
  let slot ← defineChecked (base ++ `interface)
    (mkApp3 (mkConst ``Resource.Procedure.mk) (toExpr t.sig) ty family)
  return ⟨g.body,t.vars,api,checked,g.rows,⟨t.sig,slot,f.contract⟩,g.lib⟩

def Realizes (i : Image) (api : Resource.Contract) : Prop :=
  ∀ [_m : Model] (n : Nat), i.cost ≤ n →
    Satisfies i ((api SpatialProp inferInstance).spec i.body.cfg.signature n)

theorem realizes (i : Image) (p : Resource.Procedure) (ok : Resource.Implements i p)
    (g : p.Ghost) : Realizes i (p.family g) :=
  fun [_] _ space => (ok.2 g).satisfies space

private def pack : List Expr → MetaM Expr
  | [] => pure (mkConst ``Unit.unit)
  | [x] => pure x
  | x :: xs => do Meta.mkAppM ``Prod.mk #[x,← pack xs]

def publish (base : Name) (program entry : Expr) (c : Certified)
    (providers : List Target) : MetaM Target := do
  let image ← defineChecked (base ++ `image) (mkApp2 (mkConst ``Image.mk) program entry)
  discard <| defineChecked (base ++ `run) (mkApp (mkConst ``Image.run) image)
  discard <| defineChecked (base ++ `runBytes) (mkApp (mkConst ``Image.runBytes) image)
  let (_,bound) ← bindSlots base (mkConst ``Resource.Procedure) (mkConst ``Resource.Implements)
    image c.lib providers
  let linked ← Meta.mkAppM ``Svr.Link.SlotBinding.imports #[bound]
  let family ← Meta.withLocalDeclD `index (ghostType c.vars) fun w => do
    let xs := ((project w c.vars).map Prod.snd).toArray
    Meta.mkLambdaFVars #[w] (mkApp3 (mkAppN c.proof xs) image (← Meta.mkEqRefl c.body) linked)
  let p := c.slot.term
  let checked ← proveChecked (base ++ `provides)
    (mkApp2 (mkConst ``Resource.Implements) image p)
    (← Meta.mkAppM ``And.intro #[← Meta.mkEqRefl (toExpr c.slot.signature),family])
  withBindings c.vars fun args => do
    let xs := (args.map Prod.snd).toArray
    let api := mkAppN c.api xs
    let proof := mkApp4 (mkConst ``realizes) image p checked (← pack xs.toList)
    let spatial ← proveChecked (base ++ `spatial)
      (← Meta.mkForallFVars xs (mkApp2 (mkConst ``Realizes) image api))
      (← Meta.mkLambdaFVars xs proof)
    Alaya.Language.audit [spatial.constName!]
  return ⟨image,p,checked⟩

end Svr.Verification.Assertions
