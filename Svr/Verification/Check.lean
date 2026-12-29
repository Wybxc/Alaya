import Svr.Verification.Export

/-! One entry point for executable functions. The host proposes declarations
in dependency order. A failure anywhere discards the whole environment. -/
namespace Svr.Verification
open Lean Lean.Elab Alaya Svr.Spec

private def verifyAll (basis : Language.Basis) (bundle : Input.Bundle) : Term.TermElabM Json := do
  let ns ← getCurrNamespace
  let imports ← checkImports basis (ns ++ `AlayaProof) bundle.libraries
  let bindings ← Clause.bind basis (ns ++ `AlayaPredicate)
    (bundle.functions.flatMap fun f => f.requires ++ f.ensures)
  let mut prior : List (String × Provider) := []
  let mut evidence := #[]
  for f in bundle.functions do
    -- Treat the diagnostic path as a single component. It never selects
    -- an implementation, a Lean declaration or a solver tactic.
    let base := Name.str (ns ++ `checked) f.label
    try
      let providers ← match resolve f prior with
        | .ok ps => pure ps
        | .error err => throwError "{err}"
      let slots := providers.map Provider.api
      let client ← certifyClient basis imports bindings base f slots
      let record := receipt f client slots
      unless f.evidence == .null || record == f.evidence do
        throwError "stale or altered CFG plan, public interface or compiler binding"
      let linked ← linkClient base f.identity f.imports client providers
      exportProvider base linked
      prior := (f.identity,linked) :: prior
      evidence := evidence.push record
    catch e =>
      throwError "contract verification failed for {f.label}\n{e.toMessageData}"
  return Json.mkObj [("ok", true), ("checked", toJson (bundle.functions.map Input.Item.label)),
    ("evidence", .arr evidence)]

def verify (basis : Language.Basis) (bundle : Input.Bundle) : Term.TermElabM Json := do
  let state ← saveState
  try
    verifyAll basis bundle
  catch e =>
    let msg ← e.toMessageData.toString
    state.restore
    throwError "{msg}"

/-- Install checked contracts in the current namespace using the project's
own interpretation. The file is relative to the importing Lean source. -/
def checkFile (basis : Language.Basis) (file : String) : Command.CommandElabM Unit := do
  let path := ((System.FilePath.mk (← getFileName)).parent.getD ".") / file
  let program ← match Input.decode (← IO.FS.readFile path) with
    | .ok p => pure p
    | .error e => throwError "invalid SVR program: {e}"
  let result ← Command.liftTermElabM (verify basis program)
  -- Compile only executable constants, after all kernel checks have succeeded.
  -- The CLI verifies without a native-code or interpreter dependency.
  let ns ← getCurrNamespace
  let declarations := program.functions.flatMap fun f =>
    let base := Name.str (ns ++ `checked) f.label
    [base ++ `source, base ++ `image, base ++ `run]
  Command.liftCoreM <| compileDecls declarations.toArray
  IO.println (result.getObjValD "checked").compress

elab "#alaya_program " file:str : command =>
  checkFile Language.Standard.profile file.getString

end Svr.Verification
