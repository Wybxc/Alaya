import Svr.Semantics
import Svr.Verification.Input

open Svr.Semantics Svr.Verification

-- Compare every byte pair returned by the release binary with the checked
-- program's interpreter. Decode signed bytes before comparing mathematical
-- integers, so an out-of-range result cannot pass by truncation.
def main (args : List String) : IO Unit := do
  let [input, output] := args | throw (IO.userError "expected a program and Rust output")
  let data ← IO.ofExcept (Input.decode (← IO.FS.readFile input))
  let [fn] := data.functions | throw (IO.userError "expected a single function")
  let image := Image.link fn.label ⟨fn.translation.cfg, []⟩ []
  let rust ← IO.FS.readBinFile output
  unless rust.size == 3 * 2 * 256 * 256 * 2 do
    throw (IO.userError s!"unexpected Rust output length {rust.size}")
  let mut offset := 0
  for mode in [:3] do
    for flag in [:2] do
      for i in [:256] do
        for j in [:256] do
          let x := (i : Int) - 128
          let y := (j : Int) - 128
          let s : Store := fun
            | 0 => x
            | 1 => y
            | 2 => flag
            | 3 => mode
            | _ => 0
          let .returned r := image.run 512 s
            | throw (IO.userError s!"stuck on {x}, {y}, {flag}, {mode}")
          let expected := (rust[offset]!.toInt8.toInt, (rust[offset+1]!.toNat : Int))
          let actual := (r 0, r 1)
          unless actual == expected do
            throw (IO.userError s!"{x}, {y}, {flag}, {mode} gave Rust {expected}, Lean {actual}")
          offset := offset + 2
  IO.println s!"Rust and Lean agreed on all {offset / 2} inputs"
