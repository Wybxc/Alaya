import Alaya.Language.Cli

open Alaya.Language

def main (args : List String) : IO UInt32 :=
  Cli.run Standard.profile (fun _ => #[{module := `Alaya.Language.Module}]) args
