import Lean

namespace Alaya.Language.Cli
open Lean

abbrev KernelCheck := String → MetaM Json → IO (Except String Json)

/-- Load the verifier's fixed imports once. Every use gets a fresh Core and
Meta state over the original environment, including after a failed check. -/
def loadKernel (imports : Array Import) : IO KernelCheck := do
  initSearchPath (← findSysroot)
  let env ← importModules imports {}
  return fun file act => do
    let core : Core.Context := {
      fileName := file, fileMap := default, maxRecDepth := 16384, maxHeartbeats := 4000000000 }
    let run : MetaM (Except String Json) := do
      try return .ok (← act)
      catch e => return .error (← e.toMessageData.toString)
    let (answer, _, _) ← run.toIO core {env}
    return answer

def inKernel (imports : Array Import) (file : String) (act : MetaM Json) : IO (Except String Json) := do
  (← loadKernel imports) file act

def report : Except String Json → IO UInt32
  | .ok json => do
    IO.println json.compress
    return 0
  | .error reason => do
    IO.println (Json.mkObj [("ok", false), ("diagnostic", reason)]).compress
    return 1

end Alaya.Language.Cli
