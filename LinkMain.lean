import Svr.Runner
import Svr.Link.Assemble

open Lean Svr.Proofs Svr.Limits

private def prepare (lib : Bool) (api data : String) : Except String Json := do
  let h ← input api
  let book ← (Json.parse data).bind Codec.book
  if lib then
    h.matchesBook book
    requests (producer h) book
  else requests (consumer h) book

private def publicModules : Array Import :=
  #[{module := `Svr.Link.Consumer}, {module := `LimitExports}]

private def execute : List String → IO (Except String Json)
  | ["catalog"] => return .ok (Codec.basis profile)
  | [mode, header, ir] => do
    unless mode == "library" || mode == "client" do return .error "expected library or client"
    return prepare (mode == "library") (← IO.FS.readFile header) (← IO.FS.readFile ir)
  | ["exports", header, ir, evidence] => do
    let api ← IO.FS.readFile header
    let book ← IO.FS.readFile ir
    let proof ← IO.FS.readFile evidence
    Svr.inKernel #[{module := `Svr.Link.Public}] ir (checkedExports api book proof)
  | ["provider", header, file, crate] => do
    let api ← IO.FS.readFile header
    let body ← IO.FS.readFile file
    let root ← IO.FS.readFile crate
    Svr.inKernel #[{module := `Svr.Link.Assemble}] file (verifyProvider api body root)
  | ["verify", header, ir, cert, source, root] => do
    let api ← IO.FS.readFile header
    let program ← IO.FS.readFile ir
    let receipts ← IO.FS.readFile cert
    let body ← IO.FS.readFile source
    let dispatch ← IO.FS.readFile root
    Svr.inKernel publicModules ir (clientWP api program receipts body dispatch)
  | _ => return .error "svr-link catalog | (library|client) API IR | exports API IR EVIDENCE | provider API FILE ROOT | verify API IR EVIDENCE FILE ROOT"

def main (args : List String) : IO UInt32 := do Svr.report (← execute args)
