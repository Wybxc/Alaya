import Lean

namespace Alaya.Language.Cli
open Lean

abbrev KernelCheck := String → MetaM Json → IO (Except String Json)

/-- Each request starts with fresh Core and Meta state over the original
environment, including after a failed check. -/
def kernel (env : Environment) : KernelCheck := fun file act => do
  -- Core actions read the context directly. Tactics and synchronous
  -- kernel checks read the options, including on the archive-only path.
  let opts := maxRecDepth.set {} 16384
  let core : Core.Context := {
    fileName := file, fileMap := default, options := opts
    maxRecDepth := maxRecDepth.get opts, maxHeartbeats := 4000000000 }
  let run : MetaM (Except String Json) := do
    try return .ok (← act)
    catch e => return .error (← e.toMessageData.toString)
  let (answer, _, _) ← run.toIO core {env}
  return answer

/-- The proof checker needs only the kernel declarations. -/
def loadKernel (imports : Array Import) : IO KernelCheck := do
  initSearchPath (← findSysroot)
  return kernel (← importModules imports {})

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
