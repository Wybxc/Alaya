import Svr.Verification.Certify
import Svr.Verification.Assertions.Certify

/-! Separate compilation of clients. The manifest selects an existing proof
and enforces an exact match of the declared contract and all public slots.
Only reuseCFG can certify a linked client without running the prover again. -/
namespace Svr.Verification
open Svr.Protocol
open Lean Lean.Elab Alaya Svr.Spec

def atomicCheck {α : Type} (work : Term.TermElabM α) : Term.TermElabM α := do
  let state ← saveState
  try work
  catch e =>
    let msg ← e.toMessageData.toString
    state.restore
    throwError "{msg}"

def checkedName (ns : Name) (label : String) := Name.str (ns ++ `checked) label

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
    if let .error err := Svr.Link.checkSlots f c.slots.length then throwError "{err}"
    let base := checkedName ns f.label
    let result ← if f.spatial || c.slots.any Input.Slot.spatial then do
        let slots ← c.slots.zipIdx.mapM fun (s,i) =>
          Assertions.publicSlot basis imports ((base ++ `slot).num i) s bindings
        let proof ← Assertions.certify basis imports base f slots none bindings
        pure proof.slot.description
      else do
        let slots ← c.slots.mapM fun s => do return ← API.ofSlot bindings s
        let proof ← certifyClient basis imports bindings base f slots
        pure proof.api.description
    let inputs := signature f (c.slots.map Input.Slot.description) data.libraries
    manifest := manifest.push (manifestEntry f.label inputs result)
  discard <| defineChecked (ns ++ `clientManifest) (toExpr (Json.arr manifest).compress)

structure Compiled where
  base : Name
  label : String
  inputs : Json
  result : Input.Slot

def compiledClients (ns : Name) (bundle : Input.Bundle) : MetaM (List Compiled) := do
  let .defnInfo decl ← getConstInfo (ns ++ `clientManifest) | throwError "missing client manifest"
  let .lit (.strVal contents) := decl.value | throwError "invalid client manifest"
  let records ← match decodeManifest contents with
    | .ok records => pure records
    | .error msg => throwError "{msg}"
  records.mapM fun entry => do
    unless bundle.functions.any (·.label == entry.label) do throwError "missing compiled client {entry.label}"
    return ⟨checkedName ns entry.label, entry.label, entry.inputs, entry.result⟩

def reuseFor (clients : List Compiled) (f : Input.Procedure) (slots : List Json)
    (libraries : List (String × Json)) : MetaM (Option (Name × Input.Slot)) := do
  let some c := clients.find? (·.label == f.label) | return none
  unless signature f slots libraries == c.inputs do
    throwError "compiled client contract, proof imports or public slots changed"
  return some (c.base, c.result)

def readRelative (file : String) : Command.CommandElabM String := do
  let path := ((System.FilePath.mk (← getFileName)).parent.getD ".") / file
  IO.FS.readFile path

def clientsFile (basis : Language.Basis) (file : String) : Command.CommandElabM Unit := do
  let clients ← match Input.decodeClients (← readRelative file) with
    | .ok data => pure data
    | .error e => throwError "invalid SVR clients: {e}"
  Command.liftTermElabM (compileClients basis clients)

elab "#svr_clients " file:str : command =>
  clientsFile Language.Standard.profile file.getString

end Svr.Verification
