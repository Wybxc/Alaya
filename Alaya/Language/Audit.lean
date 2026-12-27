import Lean

namespace Alaya.Language
open Lean

/-- Check transitive kernel assumptions on the installed declaration. -/
def audit (names : List Name) : CoreM Unit := do
  for n in names do
    let _ ← getConstInfo n
    let deps ← collectAxioms n
    for ax in deps do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"

end Alaya.Language
