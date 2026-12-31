import Svr.Verification.Assertions.Solve
import Svr.Verification.Binding
import Svr.Verification.Mode
import Svr.Protocol
import Svr.Semantics.ABI
import Svr.Logic.Typing.Function

/-! A user assertion has its own public contract. Retain the universal
theorem and export a general FunctionSpec for the actual linked image. -/
namespace Svr.Verification.Assertions
open Svr.Spec (Correctness HeapEffect)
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
      let rank ← h.rank.mapM (measure t here env)
      try
        let proof ← discharge t here env h.index h.inv h.rules rank
        Meta.mkLambdaFVars #[s,w,valid,fixed] proof
      catch ex =>
        throwError "at loop {row.site.control.pc}, preservation or exit failed\n{ex.toMessageData}"

private def withFacts (t : Task) (seed : Expr) (k : MetaM Expr) : MetaM Expr := do
  let some (facts,proof) := t.facts | return ← k
  Meta.withLocalDeclD `facts (mkApp facts seed) fun h => do
    let body ← k
    return mkApp (← Meta.mkLambdaFVars #[h] body) (mkApp proof seed)

private def solution (t : Task) (vars : Bindings) : MetaM Expr :=
  withContext vars fun c => do
    let inputs := t.sig.inputs.zipIdx.map (fun (ty,i) => (ty,vals c.seed i))
    Meta.withLocalDeclD `accepted (bounds inputs) fun h => do
      let body ← withFacts t c.seed do
        let entry ← try
          discharge t c (c.input t.sig) (t.graph.rows.size-1) t.pre (t.graph.contract.toList.flatMap (·.rules)) none true
        catch ex =>
          throwError "from the spatial precondition\n{ex.toMessageData}"
        let mut rest := mkConst ``True.intro
        for header in t.headers.reverse do
          let step ← preservation t c header
          rest ← Meta.mkAppM ``And.intro #[step,rest]
        Meta.mkAppM ``And.intro #[entry,rest]
      Meta.mkLambdaFVars #[c.carrier,c.bi,c.cells,c.seed,h] body

structure Certified where
  body : Expr
  vars : Bindings
  api : Expr
  proof : Expr
  rows : Array Row
  slot : Slot
  slots : List Slot
  lib : Expr

/-- Keep a small contract at call sites. Its agreement with the public
ABI is checked once when the procedure family enters the environment. -/
def compact (declared projected : Resource.Contract) (_ : declared = projected) :
    Resource.Contract := projected

/-- The abbreviated terms used for inference must reduce to the same
input/output claims as the original interface, including frozen fields. -/
def projectedFields (api : Svr.Spec.PublicSpec) (pre : Values → Prop)
    (post : Values → Values → Prop) (_ : api.inputClaims = pre) (_ : api.outputClaims = post) :
    Resource.Procedure :=
  ⟨api.signature,Unit,fun _ _ b =>
    ⟨fun _ s => Alaya.BI.emptyFact b (pre s),fun _ s r => Alaya.BI.emptyFact b (post s r)⟩,api.mode,.stable⟩

def fieldInterface (bindings : Svr.Spec.Clause.Bindings) (sg : Svr.Rust.Signature)
    (pre post : List Svr.Spec.Clause) (spec : Expr) : MetaM Expr := do
  let c ← projectFields bindings sg pre post spec
  return mkApp5 (mkConst ``projectedFields) spec c.pre c.post
    (← Meta.mkEqRefl c.pre) (← Meta.mkEqRefl c.post)

private def declareSpec (mode : Correctness) (effect : HeapEffect) (base : Name) (lib : Library) (sg : Svr.Rust.Signature)
    (pre post : Option Application) (vars : Bindings) (fields : Option Constraints) : MetaM (Expr × Expr) := do
  let api ← withBindings vars fun args => do
    let xs := (args.map Prod.snd).toArray
    let spec ← contract lib sg pre post args fields
    defineChecked (base ++ `spec) (← Meta.mkLambdaFVars xs spec)
  let ty := ghostType vars
  let family ← Meta.withLocalDeclD `index ty fun w => do
    let args := project w vars
    let declared := mkAppN api (args.map Prod.snd).toArray
    let body ← if fields.isSome then do
        let projected ← contract lib sg pre post args fields true
        pure (mkApp3 (mkConst ``compact) declared projected (← Meta.mkEqRefl declared))
      else pure declared
    Meta.mkLambdaFVars #[w] body
  let slot ← defineChecked (base ++ `interface)
    (mkApp5 (mkConst ``Resource.Procedure.mk) (toExpr sg) ty family (toExpr mode) (toExpr effect))
  return (api,slot)

/-- Reconstruct precisely the meaning available to a client without a
provider body, including the ABI projection and the ghost telescope. -/
def publicSlot (basis : Alaya.Language.Basis) (imports : Imports) (base : Name)
    (s : Input.Slot) (bindings : Svr.Spec.Clause.Bindings) : MetaM Slot := do
  if !s.spatial then
      let api ← specification bindings s.signature s.requires s.ensures s.mode
      let term ← fieldInterface bindings s.signature s.requires (postconditions s.signature s.ensures) api
      return ⟨s.mode,s.signature,term,s.description,.stable⟩
  let site ← s.predicate.mapM fun claim => do
    match publicPredicate s.signature claim with
    | .ok site => pure site
    | .error msg => throwError "invalid spatial interface\n{msg}"
  let lib ← declarations basis imports base site.toList
  let (vars,pre,post) ← parameters lib s.signature site
  let fields ← fieldsFor bindings s.signature s.requires s.ensures s.mode
  let (_,slot) ← declareSpec s.mode s.effect base lib s.signature pre post vars fields
  return ⟨s.mode,s.signature,slot,s.description,s.effect⟩

theorem reuseCFG (mode : Correctness) (effect : HeapEffect) (old current : Source) (slots : List Resource.Procedure) (api : Resource.Contract)
    (same : old = current) (proof : Resource.Correct old.body slots api mode effect) :
    Resource.Correct current.body slots api mode effect :=
  same ▸ proof

def Realizes (i : Image) (api : Resource.Contract) (mode : Correctness := .total)
    (effect : HeapEffect := .stable) : Prop :=
  TypedFunction i mode (fun [_] n => (api SpatialProp inferInstance).spec i.body.cfg.signature n effect)

theorem realizes (i : Image) (p : Resource.Procedure) (ok : Resource.Implements i p)
    (g : p.Ghost) : Realizes i (p.family g) p.mode p.effect :=
  fun [_] _ space => (ok.2 g).satisfies space

/-- An abstract Rust operation has no image until it is bound. The
same client proof works for every linkage that supplies the contracts. -/
def OpenSpatial (mode : Correctness) (body : Body) (slots : List Resource.Procedure) (api : Resource.Contract)
    (effect : HeapEffect := .stable) :=
  ∀ i : Image, i.body = body → Link.Supplied Resource.Implements i slots → Realizes i api mode effect

theorem openSpatial (mode : Correctness) (body : Body) (slots : List Resource.Procedure) (api : Resource.Contract)
    (effect : HeapEffect) (proof : Resource.Correct body slots api mode effect) :
    OpenSpatial mode body slots api effect :=
  fun i code supplied [_] _ space => (proof i code supplied).satisfies space

private def establish (base : Name) (t : Task) (vars : Bindings) (instanceSpec : Expr) :
    MetaM Expr := do
  let g := t.graph
  let xs := (vars.map Prod.snd).toArray
  let graph ← g.reify base
  let eff := mkApp (mkConst ``Resource.Demand.effect) graph.entry.need
  let expected := toExpr g.effect
  let stack := mkNatLit (objectCost g.code.body.cfg.objects)
  let actual := mkApp2 (mkConst ``HeapEffect.external) eff stack
  let budget ← proveChecked (base ++ `effectBound) (← Meta.mkEq actual expected) (← Meta.mkEqRefl expected)
  let plan ← defineChecked (base ++ `derivation) (← Meta.mkLambdaFVars xs (← derivation t graph vars))
  let p := mkAppN plan xs
  let obligations := mkApp3 (mkConst ``Resource.Obligations) g.source p instanceSpec
  let evidence ← solution t vars
  let deriv ← proveChecked (base ++ `discharged) (← Meta.mkForallFVars xs obligations)
    (← Meta.mkLambdaFVars xs evidence)
  return mkAppN (mkConst ``Resource.certifyBound)
    #[g.source,p,instanceSpec,stack,expected,← Meta.mkEqRefl stack,budget,
      ← okRefl (toExpr ()),← okRefl (toExpr (roots g.code.body)),mkAppN deriv xs]

private def fullCapacity : Nat := 2^63 - 1

/-- A comparison in Rust may bound a runtime capacity. It is only a
candidate: the row proof must establish the bound for every allocation,
including those on other branches, or we retry at the full layout limit. -/
private def suggestedCapacity (cfg : CFG) : Option Nat := do
  guard (cfg.blocks.any fun b => b.terminator matches .allocArray ..)
  let mut cap := 0
  for block in cfg.blocks do
    for step in block.statements do
      match step with
      | .assign _ [.bin .le _ (.num n)] | .assign _ [.num n] =>
        cap := max cap n.toNat
      | .assign _ [.bin .lt _ (.num n)] =>
        cap := max cap (n.toNat - 1)
      | _ => pure ()
  guard (0 < cap && cap < fullCapacity)
  return cap

private def certifyIn (capacity : Nat) (mode : Correctness) (basis : Alaya.Language.Basis) (imports : Imports) (base : Name)
    (f : Input.Procedure) (slots : List Slot := [])
    (reuse : Option (Name × Input.Slot) := none) (bindings : Svr.Spec.Clause.Bindings := []) : MetaM Certified := do
  let fields ← fieldsFor bindings f.cfg.signature f.requires f.ensures mode
  let facts ← if f.uses.isEmpty then pure none else do pure (some (← factsFor imports f.uses))
  let src : Source := ⟨⟨f.cfg,slots.map Slot.signature⟩,f.loans,f.proofs⟩
  let g ← graph capacity mode base imports src slots
  if g.effect.units ≥ 2^64 - 1 then
    throwError "heap reservation exceeds the address space, prove a tighter array capacity bound"
  let t ← bind g (← library basis imports base g) fields facts
  let desc := guarantee f.contract mode g.effect
  -- A body with private resources can still expose an empty footprint.
  -- Reconstruct exactly the same family even if the ABI is scalar-only.
  let desc := if g.contract.isSome then desc else desc.setObjVal! "implicit_resources" (.bool true)
  let (api,slot) ← declareSpec mode g.effect base t.lib t.sig t.pre t.post t.vars fields
  let checked ← withBindings t.vars fun vars => do
    let xs := (vars.map Prod.snd).toArray
    let instanceSpec := mkAppN api xs
    let cert ← match reuse with
      | none => establish base t vars instanceSpec
      | some (prior,expected) => do
        unless desc == expected.description do throwError "changed client postcondition"
        let old := mkConst (prior ++ `source)
        let source := mkConst (base ++ `source)
        let same ← proveChecked (base ++ `sameSource) (← Meta.mkEq old source) (← Meta.mkEqRefl source)
        pure (mkAppN (mkConst ``reuseCFG) #[toExpr mode,toExpr g.effect,old,source,g.lib,instanceSpec,same,
          mkAppN (mkConst (prior ++ `cfg)) xs])
    proveChecked (base ++ `cfg)
      (← Meta.mkForallFVars xs (mkApp5 (mkConst ``Resource.Correct) g.body g.lib instanceSpec (toExpr mode) (toExpr g.effect)))
      (← Meta.mkLambdaFVars xs cert)
  Alaya.Language.audit [checked.constName!]
  if !f.operations.isEmpty then
    withBindings t.vars fun vars => do
      let xs := (vars.map Prod.snd).toArray
      let args := #[toExpr mode,g.body,g.lib,mkAppN api xs,toExpr g.effect]
      let openProof ← proveChecked (base ++ `spatial)
        (← Meta.mkForallFVars xs (mkAppN (mkConst ``OpenSpatial) args))
        (← Meta.mkLambdaFVars xs (mkAppN (mkConst ``openSpatial) (args.push (mkAppN checked xs))))
      Alaya.Language.audit [openProof.constName!]
  return ⟨g.body,t.vars,api,checked,g.rows,⟨mode,t.sig,slot,desc,g.effect⟩,slots,g.lib⟩

def certify (basis : Alaya.Language.Basis) (imports : Imports) (base : Name)
    (f : Input.Procedure) (slots : List Slot := [])
    (reuse : Option (Name × Input.Slot) := none) (bindings : Svr.Spec.Clause.Bindings := []) : Elab.Term.TermElabM Certified :=
  establishMode f reuse fun mode => do
    let check := fun cap => certifyIn cap mode basis imports base f slots reuse bindings
    if let some cap := suggestedCapacity f.cfg then
      let saved ← Elab.Term.saveState
      try return ← check cap
      catch _ => saved.restore
    check fullCapacity

private def pack : List Expr → MetaM Expr
  | [] => pure (mkConst ``Unit.unit)
  | [x] => pure x
  | x :: xs => do Meta.mkAppM ``Prod.mk #[x,← pack xs]

private def adapt (base : Name) (p : Target) (slot : Slot) : MetaM Target := do
  if ← Meta.isDefEq p.slot slot.term then return p
  let sig := mkApp (mkConst ``Resource.Procedure.signature) p.slot
  unless ← Meta.isDefEq sig (toExpr slot.signature) do throwError "incompatible operation signature"
  try
    let (index,evidence) ← refineSlot {slot with term := p.slot} slot
    let budget := mkApp2 (mkConst ``HeapEffect.covers) (toExpr slot.effect)
      (mkApp (mkConst ``Resource.Procedure.effect) p.slot)
    let evidence ← Meta.mkAppM ``And.intro #[← Meta.mkDecideProof budget,evidence]
    let coverage := mkApp2 (mkConst ``Correctness.covers)
      (mkApp (mkConst ``Resource.Procedure.mode) p.slot) (toExpr slot.mode)
    let evidence ← Meta.mkAppM ``And.intro #[← Meta.mkDecideProof coverage,evidence]
    let proof ← proveChecked (base ++ `refines) (mkApp3 (mkConst ``Resource.Refines) p.slot slot.term index)
      (← Meta.mkAppM ``And.intro #[← Meta.mkEqRefl sig,evidence])
    let result := mkApp6 (mkConst ``Resource.Implements.adapt)
      p.image p.slot slot.term index p.evidence proof
    return ⟨p.image,slot.term,result⟩
  catch ex =>
    throwError "function does not satisfy the spatial operation contract\n{ex.toMessageData}"

def publish (base : Name) (program entry : Expr) (c : Certified)
    (providers : List Target) : MetaM Target := do
  let image ← defineChecked (base ++ `image) (mkApp2 (mkConst ``Image.mk) program entry)
  discard <| defineChecked (base ++ `run) (mkApp (mkConst ``Image.run) image)
  discard <| defineChecked (base ++ `runBytes) (mkApp (mkConst ``Image.runBytes) image)
  unless providers.length == c.slots.length do throwError "missing spatial provider"
  let providers ← (providers.zip c.slots).zipIdx.mapM fun ((p,slot),i) =>
    adapt ((base ++ `slot).num i) p slot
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
      (← Meta.mkForallFVars xs (mkApp4 (mkConst ``Realizes) image api (toExpr c.slot.mode) (toExpr c.slot.effect)))
      (← Meta.mkLambdaFVars xs proof)
    Alaya.Language.audit [spatial.constName!]
  return ⟨image,p,checked⟩

end Svr.Verification.Assertions
