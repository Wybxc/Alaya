import Validation.Math.Expressions
import Alaya.Protocol.Proof

/-! Standalone replay. Files are data. The imported modules, base library and
catalog are all fixed before any certificate is processed. -/

open Lean Alaya.Proof

private def input (path : String) : IO (Except String Json) := do
  try
    return Json.parse (← IO.FS.readFile path)
  catch e => return .error (toString e)

private def reject (d : Diagnostic) : IO UInt32 := do
  IO.println (Protocol.report d).compress
  return 1

private def runCheck (profile : Alaya.Proof.Environment) (claim : Claim) (cert : Certificate) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Validation.Math.Expressions}] {}
  let core : Core.Context := {fileName := "<claim>", fileMap := default, maxRecDepth := 16384}
  let (result, _, _) ← (validate profile claim cert).toIO core {env}
  match result with
  | .error e => reject e
  | .ok _ =>
    IO.println (Json.mkObj [("ok", true), ("name", claim.name), ("steps", toJson cert.steps.size),
      ("conclusion", toJson cert.conclusion), ("dependencies", toJson cert.dependencies)]).compress
    return 0

def main (args : List String) : IO UInt32 := do
  let (profile, args) := match args with
    | "--expressions" :: rest => (Validation.Math.Expressions.environment, rest)
    | _ => (Catalog.standard, args)
  match args with
  | ["catalog"] =>
    IO.println (Protocol.catalog profile).compress
    return 0
  | [request, proposal] =>
    try
      match (← input request).bind Protocol.decodeClaim with
      | .error msg => reject ⟨"claim", msg, none, none⟩
      | .ok claim =>
        match ← input proposal with
        | .error msg => reject ⟨"protocol", msg, none, none⟩
        | .ok j =>
          match Protocol.decodeCertificate j with
          | .error e => reject e
          | .ok cert => runCheck profile claim cert
    catch e => reject ⟨"checker", toString e, none, none⟩
  | _ =>
    IO.eprintln "usage: alaya-check [--expressions] (catalog | CLAIM.json CERTIFICATE.json)"
    return 2
