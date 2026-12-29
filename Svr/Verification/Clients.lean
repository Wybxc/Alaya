import Svr.Verification.Certify

/-! Separate compilation of clients. The manifest selects an existing proof
and enforces an exact match of the declared contract and all public slots.
Only reuseCFG can certify a linked client without running the prover again. -/
namespace Svr.Verification
open Lean Lean.Elab Alaya Svr.Spec

def atomicCheck {α : Type} (work : Term.TermElabM α) : Term.TermElabM α := do
  let state ← saveState
  try work
  catch e =>
    let msg ← e.toMessageData.toString
    state.restore
    throwError "{msg}"

def checkedName (ns : Name) (label : String) := Name.str (ns ++ `checked) label

private def signature (f : Input.Procedure) (slots : List API) (libs : List (String × Json)) : Json :=
  let refs := libs.filter fun entry => f.uses.any (·.owner == entry.1)
  .arr #[f.contract, f.applications, toJson refs, toJson (slots.map API.description)]

/-- The only proof inputs available here are CFGs, proof programs and slot
contracts. In particular, no provider implementation or identity is decoded. -/
def compileClients (basis : Language.Basis) (data : Input.Clients) : Term.TermElabM Unit :=
    atomicCheck do
  let ns ← getCurrNamespace
  let imports ← checkImports basis (ns ++ `AlayaProof) data.libraries
  let bindings ← Clause.bind basis (ns ++ `AlayaPredicate) (data.clients.flatMap fun c =>
    c.code.requires ++ c.code.ensures ++ c.slots.flatMap (fun s => s.requires ++ s.ensures))
  let mut manifest := #[]
  for c in data.clients do
    let f := c.code
    if let .error err := f.checkSlots c.slots.length then throwError "{err}"
    let slots ← c.slots.mapM fun s => do return ← API.ofSlot bindings s
    let proof ← certifyClient basis imports bindings (checkedName ns f.label) f slots
    manifest := manifest.push (Json.arr #[.str f.label, signature f slots data.libraries,
      proof.api.description])
  discard <| defineChecked (ns ++ `clientManifest) (toExpr (Json.arr manifest).compress)

structure Compiled where
  base : Name
  label : String
  inputs : Json
  result : Input.Slot

def compiledClients (ns : Name) (bundle : Input.Bundle) : MetaM (List Compiled) := do
  let .defnInfo decl ← getConstInfo (ns ++ `clientManifest) | throwError "missing client manifest"
  let .lit (.strVal contents) := decl.value | throwError "invalid client manifest"
  let .ok (.arr records) := Json.parse contents | throwError "invalid client manifest"
  let mut compiled := []
  for entry in records do
    let .arr #[.str label, inputs, output] := entry | throwError "invalid client entry"
    let .ok api := Input.slot output | throwError "invalid client API"
    unless bundle.functions.any (·.label == label) do throwError "missing compiled client {label}"
    compiled := Compiled.mk (checkedName ns label) label inputs api :: compiled
  if compiled.isEmpty || !(compiled.map Compiled.label).Nodup then throwError "invalid client list"
  return compiled

def reuseFor (clients : List Compiled) (f : Input.Procedure) (slots : List API)
    (libraries : List (String × Json)) : MetaM (Option (Name × Input.Slot)) := do
  let some c := clients.find? (·.label == f.label) | return none
  unless signature f slots libraries == c.inputs do
    throwError "compiled client contract, proof imports or public slots changed"
  return some (c.base, c.result)

def readRelative (file : String) : Command.CommandElabM String := do
  let path := ((System.FilePath.mk (← getFileName)).parent.getD ".") / file
  IO.FS.readFile path

elab "#svr_clients " file:str : command => do
  let clients ← match Input.decodeClients (← readRelative file.getString) with
    | .ok data => pure data
    | .error e => throwError "invalid SVR clients: {e}"
  Command.liftTermElabM (compileClients Language.Standard.profile clients)

end Svr.Verification
