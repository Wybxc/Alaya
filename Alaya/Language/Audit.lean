import Lean

namespace Alaya.Language
open Lean

/-- Wait for this declaration's actual kernel result before using it.
Lean's regular asynchronous elaborator can report errors later, and
recovery can insert a placeholder. Keep neither on the verifier path. -/
def addChecked (d : Declaration) : CoreM Unit := do
  let before ← getEnv
  try
    withOptions (fun opts => Elab.async.set (debug.skipKernelTC.set opts false) false) do
      addDecl d
  catch e =>
    setEnv before
    throw e

/-- Check transitive kernel assumptions on the installed declaration. -/
def audit (names : List Name) : CoreM Unit := do
  for n in names do
    let _ ← getConstInfo n
    let deps ← collectAxioms n
    for ax in deps do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"

end Alaya.Language
