import Svr.Semantics
import Svr.Link.Resolve

open Svr.Semantics Svr.Protocol

private def load (path : String) : IO (List (String × Image)) := do
  let program ← IO.ofExcept (Input.decode (← IO.FS.readFile path))
  IO.ofExcept (Svr.Link.images program)

private def byte (n : Nat) : Radium.Byte := .plain ⟨n % 256, Nat.mod_lt _ (by decide)⟩

-- Feed identical bytes to both profiles. The machine is executable even
-- when a caller violates a precondition of the verified procedure.
def main (args : List String) : IO Unit := do
  let [debug, release, output] := args | throw (IO.userError "expected debug and release programs and Rust output")
  let dbg ← load debug
  let opt ← load release
  let operations := ["add_u8","sub_u8","mul_u8","add_i8","sub_i8","mul_i8"]
  let cases ← operations.mapM fun op => do
    let name := "downstream::" ++ op
    let some a := dbg.lookup name | throw (IO.userError s!"missing debug {name}")
    let some b := opt.lookup name | throw (IO.userError s!"missing release {name}")
    pure (op,a,b)
  let rust ← IO.FS.readBinFile output
  unless rust.size == 256 * 256 * cases.length * 2 do
    throw (IO.userError s!"unexpected arithmetic sample length {rust.size}")
  let mut offset := 0
  let mut failures := 0
  for x in [:256] do
    for y in [:256] do
      let input := [byte x, byte y]
      for (name,a,b) in cases do
        let expected := ByteResult.returned [byte rust[offset]!.toNat]
        let overflow := rust[offset+1]! == 1
        if overflow then failures := failures + 1
        unless b.runBytes 128 input == expected do
          throw (IO.userError s!"release mismatch for {name} with input bytes {x}, {y}")
        unless a.runBytes 128 input == (if overflow then .fault else expected) do
          throw (IO.userError s!"debug mismatch for {name} with input bytes {x}, {y}")
        offset := offset + 2
  IO.println s!"Both CFGs matched Rust on {offset / 2} arithmetic inputs including {failures} overflows"
