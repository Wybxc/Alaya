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

/-- Unverified execution uses the whole definition table. Forward
references and recursive calls require no ordering here. Only the proof
generator needs providers to be certified before using their contracts. -/
def program (data : Input.Bundle) : Except String Program := do
  unless (data.functions.map Input.Item.identity).Nodup do throw "duplicate rustc definition identity"
  let entries ← data.functions.mapM fun f => do
    checkSlots f.toProcedure f.imports.length
    let signatures ← f.imports.mapM fun id => do
      let some callee := data.functions.find? (·.identity == id) | throw "unknown call target"
      return callee.cfg.signature
    return FunctionDef.mk f.identity ⟨f.cfg,signatures⟩ f.imports
  return ⟨entries⟩

def images (data : Input.Bundle) : Except String (List (String × Image)) := do
  let p ← program data
  data.functions.mapM fun f => do
    let some i := p.image f.identity | throw "missing entry point"
    return (f.label,i)

end Svr.Link
