import Alaya.Language.Cli
import Svr.Verification.Check

/-! A single project interpretation can check both mathematical modules and
Rust programs. Projects using only proofs can import Alaya.Language.Cli. -/
namespace Svr.Verify
open Lean Alaya Alaya.Language

private def program (basis : Basis) (modules : Array Name) (file : String)
    (cache : Option String := none) : IO UInt32 := do
  let bundle ← match Svr.Verification.Input.decode (← IO.FS.readFile file) with
    | .ok p => pure p
    | .error e => return ← Language.Cli.report (.error s!"invalid SVR program: {e}")
  let hints ← cache.mapM fun path => do
    try
      return (Json.parse (← IO.FS.readFile path)).toOption.getD .null
    catch _ => return Json.null
  let imports : Array Import := #[{module := `Svr.Verification.Check}] ++
    modules.map fun m => {module := m}
  initSearchPath (← findSysroot)
  -- As in the Lean frontend, term elaboration needs the tactic extensions.
  -- Initialize once at process startup for the host's fixed imports, before
  -- any parallel work. The environment lives until this process exits.
  unsafe enableInitializersExecution
  let env ← importModules imports {} (loadExts := true) (leakEnv := true)
  -- Tactic elaboration refreshes its recursion budget from the options.
  -- Use the same bound as the kernel runner for the generated demands.
  let check := withOptions (fun opts => maxRecDepth.set opts 16384)
    (Svr.Verification.verify basis bundle (cache := hints)).run'
  Language.Cli.report (← Language.Cli.kernel env file check)

def library (basis : Basis) (modules : Array Name) : List String → IO UInt32
  | ["check-program", file] => program basis modules file
  | ["check-program", file, "--client-proofs", path] => program basis modules file (some path)
  | args => Language.Cli.library basis modules args

def libraries := Language.Cli.select library

end Svr.Verify
