import Alaya.Language.Linking.Interface
import Alaya.Language.Linking.Instance
import Alaya.Language.Linking.Exclusions

/-! Portable, replayable proof modules. An archive is data. Only the
client supplies the Lean interpretation and available rules. -/
namespace Alaya.Language.Archive
open Alaya Alaya.Proof Lean

/-- The last entry can be a working (non-exported) module. All predecessors
must be published, in dependency order. There is no field for a Lean name. -/
structure Entry where
  /-- Complete module input, including private programs and submitted answers. -/
  source : String
  imports : List String
  without : List String
  header : Option Interface
  forwarding : List (String × String)
  definitions : List SpecFn
  book : Book
  evidence : Option (List Answer)

private def entry (j : Json) : Except String Entry := do
  Codec.fields j ["imports", "without", "interface", "definitions", "program", "evidence", "implements"]
  let header ← Codec.opt Interface.parse (← j.getObjVal? "interface")
  let definitions ← Codec.many Protocol.decodeDefinition (← j.getObjVal? "definitions")
  if header.isSome && !definitions.isEmpty then throw "archive: two definition sources"
  let own := header.map (·.definitions) |>.getD definitions
  let book ← Codec.bookWithDefinitions (!own.isEmpty) (← j.getObjVal? "program")
  if let some h := header then h.matchesBook book
  let obligations ← Codec.opt (Codec.many Codec.law) (← j.getObjVal? "implements")
  let forwarding ← match obligations with
    | none => pure []
    | some laws => book.instanceAssignments laws
  let imports ← Codec.many Json.getStr? (← j.getObjVal? "imports")
  unless imports.Nodup do throw "archive: repeated import"
  return {
    source := j.compress
    imports, header, book, forwarding
    without := ← Codec.many Json.getStr? (← j.getObjVal? "without")
    definitions := own
    evidence := ← Codec.opt Codec.answers (← j.getObjVal? "evidence") }

private def parse (text : String) : Except String (List Entry × Entry) := do
  let j ← Json.parse text
  Codec.fields j ["format", "modules"]
  unless (← j.getObjVal? "format") == .str "alaya/archive/1" do throw "archive: wrong format"
  let entries ← Codec.many entry (← j.getObjVal? "modules")
  let some last := entries.getLast? | throw "archive: empty"
  unless (entries.map (·.book.moduleId)).Nodup do throw "archive: duplicate module"
  return (entries.dropLast, last)

private structure Loaded where
  name : String
  closure : List String
  definitions : List SpecFn
  exports : List (Law × Rule)

private structure Scope where
  closure : List String
  imported : List SpecFn
  rules : List (Law × Rule)

private def Scope.input (s : Scope) (basis : Basis) (e : Entry) : Input :=
  let init : Input := {
    basis := basis.excluding e.without
    forwarding := e.forwarding
    definitions := s.imported ++ e.definitions
    external := s.rules.map (·.1.id) }
  s.rules.foldl (fun i r => i.extend r.1 r.2) init

/-- Signatures can mention transitive definitions. Only direct dependencies
make their exported theorems available. Permissions of the host can be
narrowed, never widened by data in a package. -/
private def scope (basis : Basis) (prior : List Loaded) (e : Entry) :
    Except String Scope := do
  let direct ← e.imports.mapM fun id => do
    let some dependency := prior.find? (·.name == id)
      | throw s!"archive: missing or forward import {id}"
    return dependency
  let ids := (direct.flatMap (·.closure)).eraseDups
  let imported := (prior.filter fun p => ids.contains p.name).flatMap (·.definitions)
  let rules := direct.flatMap (·.exports)
  let s : Scope := ⟨e.book.moduleId :: ids, imported, rules⟩
  let client := s.input basis e
  if let some h := e.header then h.validate client.basis imported
  let definitions := imported ++ e.definitions
  let checked := (ValidRegistry.ofLibrary client.basis.env.base).bind (Proof.extend · definitions)
  if let .error err := checked then throw s!"archive: invalid definitions: {Wire.diagnostic err}"
  return s

private def liftCheck {α : Type} (r : Except String α) : MetaM α :=
  match r with
  | .ok a => pure a
  | .error err => throwError "{err}"

private def rootScope (basis : Basis) (prior : List Loaded) (main : Entry) :
    Except String Scope := do
  let env ← scope basis prior main
  unless prior.all (fun p => env.closure.contains p.name) do throw "archive: unrelated module"
  return env

/-- Planning only needs provisional signatures. It cannot install a theorem
and does not load a kernel or inspect the bodies of imported proofs. -/
def prepare (basis : Basis) (text : String) : Except String Json := do
  let (entries, main) ← parse text
  let mut prior : List Loaded := []
  for e in entries do
    let some h := e.header | throw "archive: private module as dependency"
    let env ← scope basis prior e
    let rules : List (Law × Rule) := h.laws.map fun l => (l, ⟨l.id, l.params, l.statement, .anonymous⟩)
    prior := prior ++ [⟨h.moduleId, env.closure, e.definitions, rules⟩]
  let env ← rootScope basis prior main
  requests (env.input basis main) main.book

/-- Public declarations of the root and their dependencies. A transitive
definition may be needed to interpret a member without being a member. -/
structure Linked extends CheckedModule where
  imported : List SpecFn
  members : List SpecFn

/- A shared dependency can occur in multiple archives of a single request.
Use the full input prefix in dependency order, never a module name, public
signature or digest. The table stays private to one basis and environment. -/
private abbrev Replayed := List (List String × Loaded)

private def linkOne (basis : Basis) (text : String) (out : Name)
    (expected : Option String) (previous : Replayed) : MetaM (Linked × Replayed) := do
  let (entries, main) ← liftCheck (parse text)
  if let some id := expected then
    unless main.header.isSome && main.book.moduleId == id do
      throwError "archive: expected a published module {id}"
  let mut prior : List Loaded := []
  let mut stack : List String := []
  let mut seen := previous
  for e in entries do
    let some h := e.header | throwError "archive: private module as dependency"
    stack := e.source :: stack
    if let some loaded := seen.lookup stack then
      prior := prior ++ [loaded]
      continue
    let env ← liftCheck (scope basis prior e)
    let imported := Name.num (out ++ `Imported) prior.length
    -- Do not let a dependency's source coordinates be interpreted in
    -- the importing file. Only the host knows the active source paths.
    let checked ← try
      verifyBook (env.input basis e) e.book e.evidence imported
    catch ex =>
      throwError "in imported proof {e.book.moduleId}\n{ex.toMessageData}"
    let loaded := Loaded.mk h.moduleId env.closure e.definitions checked.exports
    prior := prior ++ [loaded]
    seen := (stack,loaded) :: seen
  let env ← liftCheck (rootScope basis prior main)
  -- A root always installs its own public declarations under the requested name.
  let checked ← verifyBook (env.input basis main) main.book main.evidence out
  if let some h := main.header then
    let loaded := Loaded.mk h.moduleId env.closure main.definitions checked.exports
    seen := (main.source :: stack,loaded) :: seen
  return (⟨checked, env.imported, (main.header.map (·.definitions)).getD []⟩,seen)

/-- Recompute every import, including unused exports and private helpers,
before making its public, verifier-generated theorem names available. -/
def link (basis : Basis) (text : String) (out : Name)
    (expected : Option String := none) : MetaM Linked := do
  return (← linkOne basis text out expected []).1

structure Request where
  text : String
  out : Name
  expected : String
  context : String

/-- Check several published archives together. Only identical dependencies
already checked in this call can share a proof. -/
def linkMany (basis : Basis) (requests : List Request) : MetaM (List Linked) := do
  let mut seen := []
  let mut result := []
  for r in requests do
    let (m,record) ← try linkOne basis r.text r.out (some r.expected) seen
      catch ex => throwError "{r.context}\n{ex.toMessageData}"
    seen := record
    result := m :: result
  return result.reverse

def verify (basis : Basis) (text : String) (out : Name)
    (expected : Option String := none) : MetaM CheckedModule := do
  return (← link basis text out expected).toCheckedModule

def replay (basis : Basis) (text : String) : MetaM Json := do
  return (← verify basis text `Alaya.Verified).report

end Alaya.Language.Archive
