import Svr.Semantics
import Svr.Link.Resolve

open Svr.Semantics Svr.Protocol

private def check (image : Image) (s : Store) (expected : List Int) : IO Unit := do
  let .returned r := image.run 512 s
    | throw (IO.userError s!"{image.id} did not return for {s 0}, {s 1}, {s 2}")
  let layout := image.body.cfg.layout
  let .returned bytes := image.runBytes 512 (encodeABI layout.inputs s)
    | throw (IO.userError s!"{image.id} rejected its byte input")
  unless decodeABI layout.outputs bytes == some expected do
    throw (IO.userError s!"{image.id} byte ABI mismatch for {s 0}, {s 1}, {s 2}")
  let actual := (List.range expected.length).map r
  unless actual == expected do
    throw (IO.userError s!"{image.id} {s 0}, {s 1}, {s 2}: Rust {expected}, Lean {actual}")

def main (args : List String) : IO Unit := do
  let [program, samples] := args | throw (IO.userError "expected a program and Rust output")
  let data ← IO.ofExcept (Input.decode (← IO.FS.readFile program))
  let images ← IO.ofExcept (Svr.Link.images data)
  let find := fun (suffix : String) => do
    let some (_,image) := images.find? (·.1.endsWith suffix)
      | throw (IO.userError s!"missing {suffix}")
    pure image
  let first ← find "::first"
  let larger ← find "::larger_mut"
  let increase ← find "::increase_max"
  let bump ← find "::bump_twice"
  let lines := (← IO.FS.readFile samples).trimAscii.toString.splitOn "\n"
  unless lines.length == 729 do throw (IO.userError "incomplete borrowing samples")
  for line in lines do
    let some [x, y, lim, i, a, b, j, c, d, e, f, mid, g, h] :=
        (line.splitOn " ").mapM String.toInt?
      | throw (IO.userError "invalid borrowing sample")
    let s : Store := fun | 0 => x | 1 => y | 2 => lim | _ => 0
    check first s [i, a, b]
    check larger s [j, c, d]
    if x < 2147483647 && y < 2147483647 then check increase s [e, f]
    check bump s [mid, g, h]
  IO.println s!"{larger.id}: Rust and Lean agreed on returned fields and owner states for {lines.length} inputs"
