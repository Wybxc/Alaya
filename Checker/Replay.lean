import Svr.Validation.Transform.Replay
import Alaya.Language.Runner
open Lean Alaya.Proof Svr.Replay

private def failCheck (d : Diagnostic) : IO UInt32 := do
  IO.println (Protocol.report d).compress
  return 1

private def readJSON (path : String) : IO (Except String Json) := do
  try return Json.parse (← IO.FS.readFile path)
  catch e => return .error (toString e)

private def install (route : Route) (claim : Claim) (data : Json) :
    MetaM (CheckedResult Json) := do
  let name := `Svr.Replayed
  match ← validateRequest route claim data name with
  | .error e => return .error e
  | .ok (ready, deps) =>
    setEnv ready
    Alaya.Language.audit [name]
    let axioms ← collectAxioms name
    return .ok <| Json.mkObj [("ok", true), ("name", claim.name), ("dependencies", toJson deps),
      ("axioms", toJson (axioms.toList.map Name.toString))]

private def check (route : Route) (withCorrect : Bool) (request proof : String) : IO UInt32 := do
  let claim ← match (← readJSON request).bind Protocol.decodeClaim with
    | .error e => return ← failCheck (reject "claim" e)
    | .ok c => pure c
  let data ← match ← readJSON proof with
    | .error e => return ← failCheck (reject "protocol" e)
    | .ok j => pure j
  initSearchPath (← findSysroot)
  let mut imports : Array Import := #[{module := `Svr.Validation.Replay.Checker}]
  if withCorrect then imports := imports.push {module := `Svr.Validation.Runtime.Correct}
  let env ← importModules imports {}
  let core : Core.Context := {
    fileName := request, fileMap := default, maxRecDepth := 16384
    maxHeartbeats := 12000000}
  let t ← IO.monoNanosNow
  let (answer, _, _) ← (install route claim data).toIO core {env}
  let elapsed := (← IO.monoNanosNow) - t
  match answer with
  | .error e => failCheck e
  | .ok report =>
    IO.println (report.setObjVal! "check_ns" (toJson elapsed)).compress
    return 0

private def compose (mode : String) (base : System.FilePath) (request proof : String) : IO UInt32 := do
  let files := [("expressions/src/lib.rs", Svr.Owned.crateRoot),
    ("expressions/src/simplifier.rs", Svr.Owned.source), ("substitution/src/lib.rs", Svr.Substitution.source)]
  for (path, expected) in files do
    unless (← IO.FS.readFile (base / "examples" / path)) == expected do
      return ← Alaya.Language.Cli.report (.error s!"source: mismatch in {path}")
  let .ok c := (← readJSON request).bind Protocol.decodeClaim
    | return ← Alaya.Language.Cli.report (.error "protocol: invalid Alaya claim")
  let .ok r := (← readJSON proof).bind Svr.Compose.decode
    | return ← Alaya.Language.Cli.report (.error "protocol: invalid composite receipt")
  let mut mods : Array Import := #[{module := `Svr.Validation.Transform.Replay}]
  if mode != "without-subst" then mods := mods.push {module := `TransformProof}
  if mode != "without-simplify" then mods := mods.push {module := `Svr.Validation.Runtime.Correct}
  Alaya.Language.Cli.report (← Alaya.Language.Cli.inKernel mods request (Svr.Compose.install c r `Svr.ReplayedBoth))

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | [action, dir] =>
      unless action == "goals" || action == "compose-goals" do return 2
      IO.FS.createDirAll dir
      for claim in (if action == "goals" then suite else Svr.Compose.suite) do
        IO.FS.writeFile (System.FilePath.mk dir / (claim.name ++ ".claim.json"))
          ((Protocol.encodeClaim claim).compress ++ "\n")
      return 0
    | ["rewrite", request, proof] => check .rewrite false request proof
    | [mode, file, request, proof] =>
      if ["compose", "without-subst", "without-simplify"].contains mode then
        return ← compose mode file request proof
      unless mode == "run" || mode == "without-correct" do return 2
      unless (← IO.FS.readFile file) == Svr.Owned.source do
        return ← failCheck (reject "source" "source differs from the checked program")
      check .run (mode == "run") request proof
    | _ =>
      IO.eprintln "svr-check goals DIR | rewrite CLAIM CERT | (run | without-correct) SOURCE CLAIM RECEIPT"
      IO.eprintln "svr-check compose-goals DIR | (compose | without-subst | without-simplify) ROOT CLAIM RECEIPT"
      return 2
  catch e =>
    IO.eprintln s!"checker error: {e}"
    return 2
