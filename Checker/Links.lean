import Alaya.Language.Runner
import Svr.Validation.Limits.Assemble

open Lean Alaya.Language Svr.Limits

private def prepare (lib : Bool) (api data : String) : Except String Json := do
  let h ← input api
  let book ← (Json.parse data).bind Codec.book
  if lib then
    h.matchesBook book
    requests (producer h) book
  else requests (consumer h) book

private def publicModules : Array Import :=
  #[{module := `Svr.Validation.Limits.Consumer}, {module := `LimitExports}]

private def execute : List String → IO (Except String Json)
  | ["catalog"] => return .ok (Codec.basis profile)
  | ["client-source", header, ir] => do
    let api ← IO.FS.readFile header
    let program ← IO.FS.readFile ir
    return Json.str <$> directSource api program
  | [mode, header, ir] => do
    unless mode == "library" || mode == "client" do return .error "expected library or client"
    return prepare (mode == "library") (← IO.FS.readFile header) (← IO.FS.readFile ir)
  | ["exports", header, ir, evidence] => do
    let api ← IO.FS.readFile header
    let book ← IO.FS.readFile ir
    let proof ← IO.FS.readFile evidence
    Alaya.Language.Cli.inKernel #[{module := `Svr.Validation.Limits.Public}] ir (checkedExports api book proof)
  | ["provider", header, file, crate] => do
    let api ← IO.FS.readFile header
    let body ← IO.FS.readFile file
    let root ← IO.FS.readFile crate
    Alaya.Language.Cli.inKernel #[{module := `Svr.Validation.Limits.Assemble}] file (verifyProvider api body root)
  | [mode, header, ir, cert, source, root] => do
    unless mode == "verify" || mode == "verify-closed" do
      return .error "expected verify or verify-closed"
    let api ← IO.FS.readFile header
    let program ← IO.FS.readFile ir
    let receipts ← IO.FS.readFile cert
    let body ← IO.FS.readFile source
    let dispatch ← IO.FS.readFile root
    let check := if mode == "verify-closed" then closedWP else clientWP
    Alaya.Language.Cli.inKernel publicModules ir (check api program receipts body dispatch)
  | _ => return .error "svr-link catalog | (library|client|client-source) API IR | exports API IR EVIDENCE | provider API FILE ROOT | (verify|verify-closed) API IR EVIDENCE FILE ROOT"

def main (args : List String) : IO UInt32 := do Alaya.Language.Cli.report (← execute args)
