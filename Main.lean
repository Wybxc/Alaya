import Alaya.Tools.Wire
import Alaya.Transform
import Alaya.Examples.Inputs

open Alaya
open Alaya.Prelude Alaya.Inputs

def samples : List (String × Nat × Raw) :=
  [("even", 0, even), ("double", 0, evenGoal), ("add-zero", 0, addZero),
   ("map", 0, sample), ("assoc", 1, assoc (.param 0)), ("binders", 0, nested),
   ("bad-map", 0, badSample), ("unbound", 0, .var 0)]

def inspectIR (n : Nat) (e : Raw) (fuel : Option Nat) : Except String String := do
  let checked ← (check sig n [] e).mapError Wire.diagnostic
  match fuel with
  | none => return Wire.formatTy checked.ty.erase
  | some k =>
    match checked.term.normalize k with
    | .normal t => return Wire.encode n t.erase
    | .exhausted _ => throw "reduction: step budget exhausted"

def runCLI (args : List String) : IO (Except String String) := do
  match args with
  | ["emit", name] =>
    let some (n,e) := samples.lookup name | return .error s!"unknown example {name}"
    return .ok (Wire.encode n e)
  | ["check", path] | ["normalize", path] =>
    let text ← if path == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile path
    return do
      let (n, e) ← Wire.decode text
      inspectIR n e (if args.head? == some "normalize" then some 256 else none)
  | [] | ["demo"] =>
    for (name, n, e) in samples do
      match inspectIR n e none with
      | .ok ty => IO.println s!"{name}  ✓  {ty}"
      | .error why => IO.println s!"{name}  ✗  {why}"
    return .ok "Run lake test for kernel-checked correspondences and rejection tests."
  | _ => return .error "usage: alaya [demo | emit NAME | check FILE | normalize FILE]"

def main (args : List String) : IO UInt32 := do
  try
    match ← runCLI args with
    | .ok msg => IO.println msg; return 0
    | .error msg => IO.eprintln msg; return 1
  catch e =>
    IO.eprintln e.toString
    return 1
