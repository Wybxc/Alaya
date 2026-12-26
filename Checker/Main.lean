import Alaya.Library.Proof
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

private def runCheck (claim : Claim) (cert : Certificate) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Alaya.Library.Proof}] {}
  let core : Core.Context := {fileName := "<claim>", fileMap := default, maxRecDepth := 16384}
  let (result, _, _) ← (validate Catalog.standard claim cert).toIO core {env}
  match result with
  | .error e => reject e
  | .ok _ =>
    IO.println (Json.mkObj [("ok", true), ("name", claim.name), ("steps", toJson cert.steps.size),
      ("conclusion", toJson cert.conclusion), ("dependencies", toJson cert.dependencies)]).compress
    return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["catalog"] =>
    IO.println (Protocol.catalog Catalog.standard).compress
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
          | .ok cert => runCheck claim cert
    catch e => reject ⟨"checker", toString e, none, none⟩
  | _ =>
    IO.eprintln "usage: alaya-check catalog | alaya-check CLAIM.json CERTIFICATE.json"
    return 2
