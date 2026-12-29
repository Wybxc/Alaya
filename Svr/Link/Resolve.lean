import Svr.Protocol.Input
import Svr.Semantics

namespace Svr.Link
open Svr.Rust Svr.Semantics Svr.Protocol

def checkSlots (f : Input.Procedure) (count : Nat) : Except String Unit := do
  let used := f.cfg.blocks.filterMap fun b => match b.terminator with
    | .call i .. => some i
    | _ => none
  if used.any (· ≥ count) then throw "unknown, recursive or forward call"
  unless used.eraseDups == List.range count do throw "noncanonical or unused call slot"

/-- Resolve only the local slots the actual CFG uses. An import refers to
the rustc identity of a previously certified definition in the same build.
Function labels are reserved for diagnostics and declaration names. -/
def resolve {α : Type} (f : Input.Item) (prior : List (String × α)) : Except String (List α) := do
  checkSlots f.toProcedure f.imports.length
  f.imports.mapM fun id => do
    let some (_, value) := prior.find? (·.1 == id) | throw "unknown, recursive or forward call"
    return value

/-- Unverified execution for differential tests. This function does no
planning or contract inference. The verified linker also requires a
Provides proof at every slot. -/
def images (data : Input.Bundle) : Except String (List (String × Image)) := do
  let mut prior : List (String × Image) := []
  let mut result := []
  for f in data.functions do
    let imports ← resolve f prior
    let b : Body := ⟨f.cfg,imports.map (·.body.cfg.signature)⟩
    let image := Image.link f.identity b imports
    prior := (f.identity,image) :: prior
    result := (f.label,image) :: result
  return result.reverse

end Svr.Link
