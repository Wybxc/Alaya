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

/-- Resolve the abstract public interface first. A formal has no provider
identity at this stage. Even an application sees only the client's API. -/
def resolve {α : Type} (f : Input.Item) (prior : List (String × α))
    (params : List (Nat × α)) : Except String (List α) := do
  checkSlots f.toProcedure f.imports.length
  f.imports.mapM fun
    | .formal i => do
      let some (_,value) := params.find? (·.1 == i) | throw "unknown operation parameter"
      return value
    | .direct id | .apply id _ => do
      let some (_,value) := prior.find? (·.1 == id) | throw "unknown, recursive or forward call"
      return value

/-- An instance keeps its original CFG and binds only its import table.
This is the same table used by execution, byte replay and the linker. -/
structure Instance where
  key : String
  code : Input.Item
  targets : List String
  requester : String

private def key (id : String) (args : List (Nat × String)) : String :=
  if args.isEmpty then id else
    id ++ "[" ++ String.intercalate "," (args.map fun (i,x) => toString i ++ "=" ++ x) ++ "]"

private def close (f : Input.Item) (args : List (Nat × String)) (label : String) :
    Except String Instance := do
  unless args.map Prod.fst == f.operations.map Prod.fst do
    throw "operation bindings do not match the function parameters"
  let targets ← f.imports.mapM fun
    | .formal i => do
      let some (_,x) := args.find? (·.1 == i) | throw "unbound function pointer"
      return x
    | .direct id => pure id
    | .apply id bindings => pure (key id bindings)
  return ⟨key f.identity args,f,targets,label⟩

/-- Form a code image only for closed functions. The source table itself
may contain open clients with no implementations in this package. -/
def instances (data : Input.Bundle) : Except String (List Instance) := do
  unless (data.functions.map Input.Item.identity).Nodup do throw "duplicate rustc definition identity"
  let lookup := fun id => do
    let some target := data.functions.find? (·.identity == id) | throw "unknown call target"
    pure target
  let mut entries : List Instance := []
  for f in data.functions do
    checkSlots f.toProcedure f.imports.length
    for slot in f.imports do
      match slot with
      | .formal i =>
        unless f.operations.any (·.1 == i) do throw "unknown operation parameter"
      | .direct id =>
        unless (← lookup id).operations.isEmpty do throw "unbound function pointer"
      | .apply id args =>
        let target ← lookup id
        let inst ← close target args f.label
        for (i,x) in args do
          let actual ← lookup x
          let some (_,promise) := target.operations.find? (·.1 == i) | throw "unknown operation parameter"
          unless actual.operations.isEmpty && actual.cfg.signature == promise.signature do
            throw "incompatible operation signature"
        unless entries.any (·.key == inst.key) do entries := inst :: entries
    if f.operations.isEmpty then entries := (← close f [] f.label) :: entries
  return entries.reverse

/-- Unverified execution permits forward references and recursion. Only
the proof generator requires providers to precede their callers. -/
def program (data : Input.Bundle) : Except String Program := do
  let entries ← instances data
  let defs ← entries.mapM fun e => do
    let signatures ← e.targets.mapM fun id => do
      let some callee := entries.find? (·.key == id) | throw "unknown call target"
      return callee.code.cfg.signature
    return FunctionDef.mk e.key ⟨e.code.cfg,signatures⟩ e.targets
  return ⟨defs⟩

def images (data : Input.Bundle) : Except String (List (String × Image)) := do
  let p ← program data
  (data.functions.filter (·.operations.isEmpty)).mapM fun f => do
    let some i := p.image f.identity | throw "missing entry point"
    return (f.label,i)

end Svr.Link
