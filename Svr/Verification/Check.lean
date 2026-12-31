import Svr.Verification.Export
import Svr.Verification.Recursion
import Svr.Verification.Assertions.Certify

/-! One entry point for executable functions. The host proposes declarations
in dependency order. A failure anywhere discards the whole environment. -/
namespace Svr.Verification
open Svr.Protocol
open Lean Lean.Elab Alaya Svr.Spec

/-- Explicit proof instructions must be replayed as written. A kernel
proof of the underlying VC alone would not validate a requested rule or
report a hole. Clients with automatic VCs can reuse a proof candidate. -/
private def eligibleHint (cache : Option Json) (f : Input.Procedure) (slots : List API)
    (libraries : List (String × Json)) : Option (Json × Json) := do
  let data ← cache
  guard (!slots.isEmpty && f.proofs.all fun script => script.call.isNone && script.steps.all fun
    | (_, .auto) => true
    | _ => false)
  return clientHint data f (slots.map API.description) libraries

private inductive Client where
  | fields (proof : Certified) (slots : List API)
  | general (proof : Assertions.Certified)
  | recursive (proof : Recursion.Client)

private def Client.body : Client → Lean.Expr
  | .fields c _ => c.body
  | .general c => c.body
  | .recursive c => c.body

private def Client.api? : Client → Option API
  | .fields c _ => some c.api
  | .recursive c => some c.api
  | .general _ => none

private def API.asProcedure (a : API) (bindings : Clause.Bindings) : MetaM Expr :=
  Assertions.fieldInterface bindings a.signature a.assumptions a.equations a.spec

private def Client.slot (bindings : Clause.Bindings) : Client → MetaM Assertions.Slot
  | .general c => pure c.slot
  | .fields c _ => lift c.api
  | .recursive c => lift c.api
where
  lift (a : API) : MetaM Assertions.Slot := do
    return ⟨a.mode,a.signature,← a.asProcedure bindings,a.description,.stable⟩

/-- One provider table for the entire linked program. A general client
can use either proof strategy. A field-only proof must account for every
extra spatial premise before it could consume a general interface. -/
private inductive Implementation where
  | fields (p : Provider)
  | general (p : Target)

private def Implementation.target (bindings : Clause.Bindings) : Implementation → MetaM Target
  | .general p => pure p
  | .fields p => do
    return ⟨p.image,← p.api.asProcedure bindings,
     mkApp3 (mkConst ``Svr.VC.Resource.Implements.fields) p.image p.api.spec p.provides⟩

private def fixedProviders (prior : List (String × Implementation)) : List (String × Provider) :=
  prior.filterMap fun (id,p) => match p with
    | .fields a => some (id,a)
    | .general _ => none

private def verifyAll (basis : Language.Basis) (bundle : Input.Bundle) (reuse : Option Name)
    (cache : Option Json) :
    Term.TermElabM VerificationReceipt := do
  let compiled ← match reuse with
    | some ns => compiledClients ns bundle
    | none => pure []
  let ns ← getCurrNamespace
  let imports ← checkImports basis (ns ++ `AlayaProof) bundle.libraries
  let bindings ← Clause.bind basis (ns ++ `AlayaPredicate)
    (bundle.functions.flatMap fun f => f.requires ++ f.ensures ++
      f.operations.flatMap (fun (_,s) => s.requires ++ s.ensures))
  let mut clients : List (String × Client) := []
  let mut evidence := #[]
  let mut saved := []
  let mut reused := #[]
  let components ← Lean.ofExcept (Svr.Link.components bundle.functions)
  for group in components do
    let f :: _ := group.functions | throwError "empty component"
    let interfaces := clients.filterMap fun (id,p) => p.api?.map (id,·)
    if group.cyclic then
      try
        let proofs ← Recursion.certify basis imports bindings ns interfaces group.functions
        for c in proofs do
          let item := c.input
          let desc := c.slots.map API.description
          -- A compiled client describes unranked, open assumptions.
          -- Check its binding, and recheck the induction over this SCC.
          discard <| reuseFor compiled item.toProcedure desc bundle.libraries
          let record := receipt item c.plan.rows c.api.description desc
          unless item.evidence.all (· == record) do
            throwError "stale or altered CFG plan, public interface or compiler binding"
          evidence := evidence.push record
          clients := (item.identity,.recursive c) :: clients
        continue
      catch e => throwError "contract verification failed for {f.label}\n{e.toMessageData}"
    -- Treat the diagnostic path as a single component. It never selects
    -- an implementation, a Lean declaration or a solver tactic.
    let base := checkedName ns f.label
    try
      if f.decreases.isSome then
        throwError "a function-level decreases clause requires recursion"
      let resourceSlots ← Lean.ofExcept <| Svr.Link.resolve f
        (clients.map fun (id,c) => (id,c.api?.isNone)) (f.operations.map fun (i,s) => (i,s.spatial))
      if f.toProcedure.spatial || resourceSlots.any id then
        let params ← f.operations.mapM fun (i,s) => do
          return (i,Assertions.publicSlot basis imports ((base ++ `operation).num i) s bindings)
        let slots ← match Svr.Link.resolve f (clients.map fun (id,c) => (id,c.slot bindings)) params with
          | .ok ps => liftM (ps.mapM id)
          | .error err => throwError "missing spatial import contract\n{err}"
        let descriptions := slots.map Assertions.Slot.description
        let existing ← reuseFor compiled f.toProcedure descriptions bundle.libraries
        let client ← Assertions.certify basis imports base f.toProcedure slots existing bindings
        let record := receipt f client.rows client.slot.description descriptions
        unless f.evidence.all (· == record) do
          throwError "stale or altered CFG plan, public interface or compiler binding"
        evidence := evidence.push record
        clients := (f.identity,.general client) :: clients
        continue
      let params ← f.operations.mapM fun (i,s) => do return (i,← API.ofSlot bindings s)
      let slots ← match Svr.Link.resolve f interfaces params with
        | .ok ps => pure ps
        | .error err => throwError "{err}"
      let existing ← reuseFor compiled f.toProcedure (slots.map API.description) bundle.libraries
      let hint := eligibleHint cache f.toProcedure slots bundle.libraries
      let client ← certifyClient basis imports bindings base f.toProcedure slots existing
        (hint.map Prod.snd)
      if let some (key, _) := hint then
        if client.candidate != .null then
          saved := (f.label, candidate key client.candidate) :: saved
        if client.reused then reused := reused.push f.label
      let record := receipt f client.plan.rows client.api.description (slots.map API.description)
      unless f.evidence.all (· == record) do
        throwError "stale or altered CFG plan, public interface or compiler binding"
      clients := (f.identity,.fields client slots) :: clients
      evidence := evidence.push record
    catch e =>
      throwError "contract verification failed for {f.label}\n{e.toMessageData}"
  -- All images use one program. Resolve each public slot again against
  -- that program and check its independently proved provider.
  let instances ← match Svr.Link.instances bundle with
    | .ok entries => pure entries
    | .error why => throwError "{why}"
  let entries ← instances.mapM fun inst => do
    let some (_,client) := clients.find? (·.1 == inst.code.identity)
      | throwError "missing certified client"
    return (inst,client,definition inst client.body)
  let program ← defineProgram ns (entries.map (·.2.2))
  let mut prior : List (String × Implementation) := []
  for (inst,item,entry) in entries do
    try
      let base := if inst.code.operations.isEmpty then checkedName ns inst.code.label
                  else Name.str (ns ++ `specialized) inst.key
      if let .recursive member := item then
        if prior.any (·.1 == inst.key) then continue
        let batch ← member.members.mapM fun id => do
          let some (_,.recursive c,code) := entries.find? (·.1.key == id)
            | throwError "missing recursive member"
          return (c,code)
        let providers ← Recursion.bind ns program batch (fixedProviders prior)
        for (c,_) in batch, (key,p) in providers do
          exportProvider (checkedName ns c.input.label) p
          prior := (key,.fields p) :: prior
        continue
      let .fields client slots := item
        | let .general c := item | throwError "missing general contract"
          let providers ← inst.targets.mapM fun key => do
            let some (_,p) := prior.find? (·.1 == key)
              | throwError "unknown, recursive or forward call"
            return ← p.target bindings
          let checked ← Assertions.publish base program entry c providers
          prior := (inst.key,.general checked) :: prior
          continue
      if !inst.code.operations.isEmpty then
        discard <| defineChecked (base ++ `spec) client.api.spec
      let mut providers := #[]
      for key in inst.targets, expected in slots do
        let some (_,.fields actual) := prior.find? (·.1 == key)
          | throwError "unknown, recursive or forward call"
        providers := providers.push (← actual.asOperation expected ((base ++ `slot).num providers.size))
      let linked ← linkClient base program entry client providers.toList
      exportProvider base linked
      prior := (inst.key,.fields linked) :: prior
    catch e =>
      throwError "contract verification failed for {inst.requester}\n{e.toMessageData}"
  return ⟨bundle.functions.map (·.label), evidence, cache.map fun _ => saved, reused⟩

def verify (basis : Language.Basis) (bundle : Input.Bundle) (reuse : Option Name := none)
    (cache : Option Json := none) :
    Term.TermElabM VerificationReceipt :=
  atomicCheck (verifyAll basis bundle reuse cache)

/-- Install checked contracts in the current namespace using the project's
own interpretation. The file is relative to the importing Lean source. -/
def checkFile (basis : Language.Basis) (file : String) (reuse : Option Name := none) :
    Command.CommandElabM Unit := do
  let program ← match Input.decode (← readRelative file) with
    | .ok p => pure p
    | .error e => throwError "invalid SVR program: {e}"
  let result ← Command.liftTermElabM (verify basis program reuse)
  -- Compile only executable constants, after all kernel checks have succeeded.
  -- The CLI verifies without a native-code or interpreter dependency.
  let ns ← getCurrNamespace
  let declarations := program.functions.flatMap fun f =>
    let base := checkedName ns f.label
    -- A closed instance executes the original source of the open client.
    (base ++ `source) :: if f.operations.isEmpty then
      [base ++ `image, base ++ `run, base ++ `runBytes] else []
  Command.liftCoreM <| compileDecls (programName ns :: declarations).toArray
  IO.println (toJson result.checked).compress

elab "#alaya_program " file:str : command =>
  checkFile Language.Standard.profile file.getString

elab "#svr_link " file:str " using " ns:ident : command =>
  checkFile Language.Standard.profile file.getString (some ns.getId)

end Svr.Verification
