import Svr.Runner
import Svr.Proof.Module
import Svr.Proof.ExpressionWire
import Svr.Stlc.Profile
import Svr.Tree.Registry

open Lean Svr.Proofs

def execute (defaultInput : Input) : List String → IO (Except String Json)
  | ["catalog"] => return .ok (Codec.basis defaultInput.basis)
  | ["quote", file] => do
    let answers := (Json.parse (← IO.FS.readFile file)).bind Codec.answers
    return answers.map fun xs => Svr.Evidence.Codec.expressions
      (xs.map fun a => (a.path, Svr.Evidence.quoteProof a.evidence))
  | ["elaborate", file] => do
    return (Json.parse (← IO.FS.readFile file)).bind Svr.Evidence.Codec.close
  | ["plan", file] => do
    return (Json.parse (← IO.FS.readFile file)).bind Codec.book |>.bind (requests defaultInput)
  | ["check", file, evidence] => do
    let ir ← IO.FS.readFile file
    let data ← IO.FS.readFile evidence
    Svr.inKernel #[{module := `Svr.Proof.Module}, {module := `Svr.Stlc.Profile},
      {module := `Svr.Tree.Registry}] file do
      return (← fromWire defaultInput ir data `Svr.Verified).report
  | _ => return .error "usage: svr-proof catalog | plan IR | quote EVIDENCE | elaborate EXPRESSIONS | check IR EVIDENCE"

def main (args : List String) : IO UInt32 := do
  let (profile, args) := match args with
    | "--profile" :: "stlc" :: xs => (Svr.Stlc.Registry.profile, xs)
    | "--profile" :: "trees" :: xs => (Svr.TreeRegistry.profile, xs)
    | xs => (Standard.profile, xs)
  Svr.report (← execute {basis := profile} args)
