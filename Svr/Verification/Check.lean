import Svr.Verification.Export
import Svr.Verification.Clients

/-! One entry point for executable functions. The host proposes declarations
in dependency order. A failure anywhere discards the whole environment. -/
namespace Svr.Verification
open Lean Lean.Elab Alaya Svr.Spec

/-- Explicit proof instructions must be replayed as written. A kernel
proof of the underlying VC alone would not validate a requested rule or
report a hole. Clients with automatic VCs can reuse a proof candidate. -/
private def clientHint (cache : Option Json) (f : Input.Procedure) (slots : List API)
    (libraries : List (String × Json)) : Option (Json × Json) := do
  let data ← cache
  guard (!slots.isEmpty && f.proofs.all fun script => script.steps.all fun
    | (_, .auto) => true
    | _ => false)
  let key := Json.arr #[f.code, signature f slots libraries]
  let entry := data.getObjValD f.label
  return (key, if entry.getObjValD "key" == key then entry.getObjValD "proof" else .null)

private def verifyAll (basis : Language.Basis) (bundle : Input.Bundle) (reuse : Option Name)
    (cache : Option Json) :
    Term.TermElabM Json := do
  let compiled ← match reuse with
    | some ns => compiledClients ns bundle
    | none => pure []
  let ns ← getCurrNamespace
  let imports ← checkImports basis (ns ++ `AlayaProof) bundle.libraries
  let bindings ← Clause.bind basis (ns ++ `AlayaPredicate)
    (bundle.functions.flatMap fun f => f.requires ++ f.ensures)
  let mut prior : List (String × Provider) := []
  let mut evidence := #[]
  let mut saved := []
  let mut reused := #[]
  for f in bundle.functions do
    -- Treat the diagnostic path as a single component. It never selects
    -- an implementation, a Lean declaration or a solver tactic.
    let base := checkedName ns f.label
    try
      let providers ← match resolve f prior with
        | .ok ps => pure ps
        | .error err => throwError "{err}"
      let slots := providers.map Provider.api
      let existing ← reuseFor compiled f.toProcedure slots bundle.libraries
      let hint := clientHint cache f.toProcedure slots bundle.libraries
      let client ← certifyClient basis imports bindings base f.toProcedure slots existing
        (hint.map Prod.snd)
      if let some (key, _) := hint then
        if client.candidate != .null then
          saved := (f.label, Json.mkObj [("key",key), ("proof",client.candidate)]) :: saved
        if client.reused then reused := reused.push f.label
      let record := receipt f client slots
      unless f.evidence == .null || record == f.evidence do
        throwError "stale or altered CFG plan, public interface or compiler binding"
      let linked ← linkClient base f.identity f.imports client providers
      exportProvider base linked
      prior := (f.identity,linked) :: prior
      evidence := evidence.push record
    catch e =>
      throwError "contract verification failed for {f.label}\n{e.toMessageData}"
  let result := Json.mkObj [("ok", true), ("checked", toJson (bundle.functions.map (·.label))),
    ("evidence", .arr evidence)]
  if cache.isSome then
    return (result.setObjVal! "proofs" (Json.mkObj saved)).setObjVal! "reused" (toJson reused)
  return result

def verify (basis : Language.Basis) (bundle : Input.Bundle) (reuse : Option Name := none)
    (cache : Option Json := none) :
    Term.TermElabM Json :=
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
    [base ++ `source, base ++ `image, base ++ `run]
  Command.liftCoreM <| compileDecls declarations.toArray
  IO.println (result.getObjValD "checked").compress

elab "#alaya_program " file:str : command =>
  checkFile Language.Standard.profile file.getString

elab "#svr_link " file:str " using " ns:ident : command =>
  checkFile Language.Standard.profile file.getString (some ns.getId)

end Svr.Verification
