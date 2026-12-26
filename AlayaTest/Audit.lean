import Alaya
import Alaya.Examples

open Lean

-- Audit definitions as well as theorems, including proofs stored in structures.
run_cmd do
  let header := (← getEnv).header
  let mut count : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    unless (`Alaya).isPrefixOf mod do continue
    for name in data.constNames do
      for ax in ← collectAxioms name do
        unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
          logError m!"{mod}: {name} depends on {ax}"
      count := count + 1
  if count == 0 then throwError "No Alaya declarations found"
  logInfo m!"Checked the axiom dependencies of {count} Alaya declarations."
