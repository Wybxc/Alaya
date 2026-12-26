import Svr.Runner
import Svr.Proof.Answers
import Svr.Stlc.Profile
import Svr.Tree.Registry

open Lean Svr.Proofs

private def importsForReplay : Array Import :=
  #[{module := `Svr.Proof.Module}, {module := `Svr.Stlc.Profile}, {module := `Svr.Tree.Registry}]

def execute (defaultInput : Input) : List String → IO (Except String Json)
  | ["catalog"] => return .ok (Codec.basis defaultInput.basis)
  | ["quote", file] => do
    let answers := (Json.parse (← IO.FS.readFile file)).bind Codec.answers
    return answers.map fun xs => Svr.Evidence.Codec.expressions (Answers.quoteAll xs)
  | ["elaborate", file] => do
    return ((Answers.parse (← IO.FS.readFile file)).bind Answers.close).map Answers.encode
  | ["plan", file] => do
    return (Json.parse (← IO.FS.readFile file)).bind Codec.book |>.bind (requests defaultInput)
  | ["check-expressions", file, expressions] => do
    let ir ← IO.FS.readFile file
    let data ← IO.FS.readFile expressions
    Svr.inKernel importsForReplay file do
      return (← Answers.fromExpressions defaultInput ir data `Svr.Verified).report
  | ["check", "--no-search", file] => do
    let ir ← IO.FS.readFile file
    Svr.inKernel importsForReplay file do
      return (← explicitBook defaultInput ir `Svr.Verified).report
  | ["check", file, evidence] => do
    let ir ← IO.FS.readFile file
    let data ← IO.FS.readFile evidence
    Svr.inKernel importsForReplay file do
      return (← fromWire defaultInput ir data `Svr.Verified).report
  | _ => return .error "usage: svr-proof catalog | plan IR | quote EVIDENCE | elaborate EXPRESSIONS | check-expressions IR EXPRESSIONS | check --no-search IR | check IR EVIDENCE"

def main (args : List String) : IO UInt32 := do
  let (profile, args) := match args with
    | "--profile" :: "stlc" :: xs => (Svr.Stlc.Registry.profile, xs)
    | "--profile" :: "trees" :: xs => (Svr.TreeRegistry.profile, xs)
    | xs => (Standard.profile, xs)
  Svr.report (← execute {basis := profile} args)
