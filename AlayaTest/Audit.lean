import Lean

namespace AlayaTest
open Lean

/-- Check the transitive dependencies of theorems installed in the
current environment, including kernel declarations produced by replay. -/
def audit (names : List Name) : CoreM Unit := do
  for n in names do
    let _ ← getConstInfo n
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"

end AlayaTest
