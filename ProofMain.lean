import Svr.Proof.Module

open Lean Svr.Proofs

def defaultInput : Input := {basis := Standard.profile}

def inKernel (file : String) (act : MetaM Json) : IO (Except String Json) := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Svr.Proof.Module}] {}
  let core : Core.Context := {
    fileName := file, fileMap := default, maxRecDepth := 16384, maxHeartbeats := 4000000000 }
  let run : MetaM (Except String Json) := do
    try return .ok (← act)
    catch e => return .error (← e.toMessageData.toString)
  let (answer, _, _) ← run.toIO core {env}
  return answer

def execute : List String → IO (Except String Json)
  | ["catalog"] => return .ok (Codec.basis defaultInput.basis)
  | ["plan", file] => do
    return (Json.parse (← IO.FS.readFile file)).bind Codec.book |>.bind (requests defaultInput)
  | ["check", file, evidence] => do
    let ir ← IO.FS.readFile file
    let data ← IO.FS.readFile evidence
    inKernel file do return (← fromWire defaultInput ir data `Svr.Verified).report
  | _ => return .error "usage: svr-proof catalog | plan IR | check IR EVIDENCE"

def main (args : List String) : IO UInt32 := do
  match ← execute args with
  | .ok json =>
    IO.println json.compress
    return 0
  | .error reason =>
    IO.println (Json.mkObj [("ok", false), ("diagnostic", reason)]).compress
    return 1
