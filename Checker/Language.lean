import Alaya.Language.Cli

open Lean Alaya.Language

private def imports : Array Import := #[{module := `Alaya.Language.Checking.Module}]

/-- Internal test transport. Requests select the same operations as a single
invocation. They cannot choose imports, extend the basis or share theorems. -/
private def batch (file : String) : IO UInt32 := do
  let decoded := (Json.parse (← IO.FS.readFile file)).bind (fromJson? (α := List (List String)))
  let .ok requests := decoded | return ← Cli.report (.error "expected a list of checker arguments")
  let kernel ← Cli.loadKernel imports
  let mut results := #[]
  let mut failed := false
  for args in requests do
    let result ← Cli.execute kernel {basis := Standard.profile} args
    if let .error _ := result then failed := true
    results := results.push <| match result with
      | .ok value => Json.mkObj [("value", value)]
      | .error reason => Json.mkObj [("error", reason)]
  IO.println (Json.arr results).compress
  return if failed then 1 else 0

def main (args : List String) : IO UInt32 :=
  match args with
  | ["--batch", file] => batch file
  | _ => Cli.run Standard.profile (fun _ => imports) args
