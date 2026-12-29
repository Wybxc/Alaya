import Lean

/-! Check transitive **declaration** dependencies of installed proofs.
A catalog of allowed rules alone does not say which implementations or
indirect helpers actually occur in the generated declarations. This is
an executable audit of Lean's current environment. -/
namespace Svr.DependencyAudit
open Lean

def references (roots : List Name) : CoreM NameSet := do
  let mut seen : NameSet := {}
  let mut todo := roots
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let info ← getConstInfo n
    for dep in info.getUsedConstantsAsSet do
      if !seen.contains dep then todo := dep :: todo
  return seen

def check (roots required excluded : List Name) : CoreM Unit := do
  let deps ← references roots
  for n in required do
    unless deps.contains n do throwError "missing dependency {n} of {roots}"
  for n in excluded do
    let _ ← getConstInfo n
    if deps.contains n then throwError "unexpected dependency {n} of {roots}"

end Svr.DependencyAudit
