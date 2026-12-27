import Alaya.Language.Cli
import Svr.Runtime.SmartProof
import Svr.Transform.Law
import Svr.Stlc.Profile
import Svr.Tree.Registry

open Lean Alaya.Language

private def importsForReplay (i : Input) : Array Import :=
  let base : Array Import := #[{module := `Alaya.Language.Module}, {module := `Svr.Stlc.Profile},
    {module := `Svr.Tree.Registry}, {module := `Svr.Runtime.Smart}]
  if i.basis.env.rules.any (·.theoremName == ``Svr.Owned.Smart.value_sum) then
    base.push {module := `Svr.Runtime.SmartProof}
  else base

def main (args : List String) : IO UInt32 := do
  let (profile, args) := match args with
    | "--profile" :: "stlc" :: xs => (Svr.Stlc.Registry.profile, xs)
    | "--profile" :: "substitution" :: xs => (Svr.Substitution.lawBasis, xs)
    | "--profile" :: "zero" :: xs => (Svr.Owned.Smart.profile, xs)
    | "--profile" :: "simplify" :: xs => (Svr.Owned.Smart.client, xs)
    | "--profile" :: "trees" :: xs => (Svr.TreeRegistry.profile, xs)
    | xs => (Standard.profile, xs)
  Cli.run profile importsForReplay args
