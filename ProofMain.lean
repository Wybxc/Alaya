import Svr.Runner
import Svr.Runtime.SmartProof
import Svr.Transform.Law
import Svr.Proof.Exclusions
import Svr.Proof.Surface.Driver
import Svr.Proof.Surface.ModuleClosed
import Svr.Stlc.Profile
import Svr.Tree.Registry

open Lean Svr.Proofs

private def importsForReplay (i : Input) : Array Import :=
  let base : Array Import := #[{module := `Svr.Proof.Module}, {module := `Svr.Stlc.Profile},
    {module := `Svr.Tree.Registry}, {module := `Svr.Runtime.Smart}]
  if i.basis.env.rules.any (·.theoremName == ``Svr.Owned.Smart.value_sum) then
    base.push {module := `Svr.Runtime.SmartProof}
  else base

private def checkFile (checker : Input → String → String → Option String → Name → MetaM Json)
    (defaultInput : Input) (spec file : String) (tail : List String) : IO (Except String Json) := do
  let lowered ← match tail with
    | [] => pure none
    | [ir] => some <$> IO.FS.readFile ir
    | _ => return .error "expected at most one Rust lowering"
  let declaration ← IO.FS.readFile spec
  let text ← IO.FS.readFile file
  Svr.inKernel (importsForReplay defaultInput) file do
    checker defaultInput declaration text lowered `Svr.Fixed

def execute (defaultInput : Input) : List String → IO (Except String Json)
  | ["catalog"] => return .ok (Codec.basis defaultInput.basis)
  | ["check-derivation", spec, certificate] => do
    let declaration ← IO.FS.readFile spec
    let data ← IO.FS.readFile certificate
    Svr.inKernel (importsForReplay defaultInput) certificate do
      Rust.original defaultInput declaration data `Svr.Fixed.judgment
  | ["write-theorem", spec, certificate] => do
    return Rust.writeTheorem (← IO.FS.readFile spec) (← IO.FS.readFile certificate)
  | ["write-function", spec, certificate] => do
    return Rust.writeFunction (← IO.FS.readFile spec) (← IO.FS.readFile certificate)
  | "check-theorem" :: spec :: file :: tail =>
    checkFile Rust.checkTheorem defaultInput spec file tail
  | "check-function" :: spec :: file :: tail =>
    checkFile Rust.checkFunction defaultInput spec file tail
  | ["quote", file] => do
    let answers := (Json.parse (← IO.FS.readFile file)).bind Codec.answers
    return answers.map fun xs => Svr.Evidence.Codec.expressions (Answers.quoteAll xs)
  | ["closed-source", "--module", file] => do
    let ir ← IO.FS.readFile file
    return (Svr.Evidence.Surface.moduleSource defaultInput ir `Svr.Verified).map Json.str
  | ["closed-source", file] => do
    let ir ← IO.FS.readFile file
    return (Svr.Evidence.Surface.closedSource defaultInput ir).map Json.str
  | ["source", file] => do
    let answers := (Json.parse (← IO.FS.readFile file)).bind Svr.Proofs.Codec.answers
    return answers.map fun xs => .str (Svr.Evidence.Surface.source xs)
  | ["read-source", file] => do
    return (Svr.Evidence.Surface.recover (← IO.FS.readFile file)).map fun (terms,_) =>
      Svr.Evidence.Codec.expressions terms
  | ["elaborate", file] => do
    return ((Answers.parse (← IO.FS.readFile file)).bind Answers.close).map Answers.encode
  | ["plan", file] => do
    return (Json.parse (← IO.FS.readFile file)).bind Codec.book |>.bind (requests defaultInput)
  | ["check-closed", "--module", file, expressions] => do
    let ir ← IO.FS.readFile file
    let data ← IO.FS.readFile expressions
    Svr.inKernel (importsForReplay defaultInput) file do
      return (← Svr.Evidence.Surface.checkModule defaultInput ir data `Svr.Verified).report
  | ["check-closed", file, expressions] => do
    let ir ← IO.FS.readFile file
    let data ← IO.FS.readFile expressions
    Svr.inKernel (importsForReplay defaultInput) file do
      return (← Svr.Evidence.Surface.checkClosed defaultInput ir data `Svr.Verified).report
  | ["check-source", file, expressions] => do
    let ir ← IO.FS.readFile file
    let data ← IO.FS.readFile expressions
    Svr.inKernel (importsForReplay defaultInput) file do
      return (← Svr.Evidence.Surface.checkSource defaultInput ir data `Svr.Verified).report
  | ["check-expressions", file, expressions] => do
    let ir ← IO.FS.readFile file
    let data ← IO.FS.readFile expressions
    Svr.inKernel (importsForReplay defaultInput) file do
      return (← Answers.fromExpressions defaultInput ir data `Svr.Verified).report
  | ["check", "--no-search", file] => do
    let ir ← IO.FS.readFile file
    Svr.inKernel (importsForReplay defaultInput) file do
      return (← explicitBook defaultInput ir `Svr.Verified).report
  | ["check", file, evidence] => do
    let ir ← IO.FS.readFile file
    let data ← IO.FS.readFile evidence
    Svr.inKernel (importsForReplay defaultInput) file do
      return (← fromWire defaultInput ir data `Svr.Verified).report
  | _ => return .error ("usage: svr-proof [--profile stlc|trees|substitution|simplify|simplify-baseline|zero] [--without RULE]... catalog | plan IR | (quote|source) EVIDENCE | " ++
      "closed-source [--module] IR | read-source FILE | elaborate EXPRESSIONS | check-source IR FILE | " ++
      "check-closed [--module] IR FILE | " ++
      "check-expressions IR EXPRESSIONS | check --no-search IR | check IR EVIDENCE | " ++
      "(check-derivation|write-theorem|write-function) SPEC CERTIFICATE | " ++
      "(check-theorem|check-function) SPEC SOURCE.rs [IR]")

private def exclusions : List String → List String × List String
  | "--without" :: id :: args =>
    let (ids, rest) := exclusions args
    (id :: ids, rest)
  | args => ([], args)

def main (args : List String) : IO UInt32 := do
  let (profile, args) := match args with
    | "--profile" :: "stlc" :: xs => (Svr.Stlc.Registry.profile, xs)
    | "--profile" :: "substitution" :: xs => (Svr.Substitution.lawBasis, xs)
    | "--profile" :: "zero" :: xs => (Svr.Owned.Smart.profile, xs)
    | "--profile" :: "simplify" :: xs => (Svr.Owned.Smart.client, xs)
    | "--profile" :: "simplify-baseline" :: xs => (Svr.Owned.lawBasis, xs)
    | "--profile" :: "trees" :: xs => (Svr.TreeRegistry.profile, xs)
    | xs => (Standard.profile, xs)
  let (ids, args) := exclusions args
  for id in ids do
    unless profile.env.rules.any (·.id == id) do
      return ← Svr.report (.error s!"unknown rule to remove: {id}")
  match ← execute {basis := profile.excluding ids} args with
  | .ok (.str source) => IO.print source; return 0
  | result => Svr.report result
