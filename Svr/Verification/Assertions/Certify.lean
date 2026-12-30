import Svr.Verification.Assertions.Solve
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
  deriving Inhabited

def certify (basis : Alaya.Language.Basis) (imports : Imports) (base : Name)
    (f : Input.Procedure) : MetaM Certified := do
  unless f.requires.isEmpty && f.ensures.isEmpty && f.uses.isEmpty && f.operations.isEmpty do
    throwError "put all assertions and rules in the spatial specification"
  let src : Source := ⟨⟨f.cfg,[]⟩,f.loans,f.proofs⟩
  let g ← graph base src
  let t ← bind g (← library basis imports base g)
  let body := mkApp (mkConst ``Source.body) g.source
  withBindings t.vars fun vars => do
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
      (← Meta.mkForallFVars xs (mkApp2 (mkConst ``Resource.Correct) body instanceSpec))
      (← Meta.mkLambdaFVars xs cert)
    Alaya.Language.audit [checked.constName!]
    return ⟨body,t.vars,api,checked,g.rows⟩

def Realizes (i : Image) (api : Resource.Contract) : Prop :=
  ∀ [_m : Model] (n : Nat), objectCost i.body.cfg.objects ≤ n →
    Satisfies i ((api SpatialProp inferInstance).spec i.body.cfg.signature n)

theorem realizes (i : Image) (api : Resource.Contract) (proof : Resource.Correct i.body api) :
    Realizes i api := fun [_] => proof.satisfies i rfl

def publish (base : Name) (program entry : Expr) (c : Certified) : MetaM Unit := do
  let image ← defineChecked (base ++ `image) (mkApp2 (mkConst ``Image.mk) program entry)
  discard <| defineChecked (base ++ `run) (mkApp (mkConst ``Image.run) image)
  discard <| defineChecked (base ++ `runBytes) (mkApp (mkConst ``Image.runBytes) image)
  withBindings c.vars fun args => do
    let xs := (args.map Prod.snd).toArray
    let api := mkAppN c.api xs
    let proof := mkApp3 (mkConst ``realizes) image api (mkAppN c.proof xs)
    let spatial ← proveChecked (base ++ `spatial)
      (← Meta.mkForallFVars xs (mkApp2 (mkConst ``Realizes) image api))
      (← Meta.mkLambdaFVars xs proof)
    Alaya.Language.audit [spatial.constName!]

end Svr.Verification.Assertions
