import Alaya.Language.Wire
import Alaya.Language.Checking.Account

namespace Alaya.Language
open Alaya Alaya.Proof Lean

def Input.extend (i : Input) (law : Law) (rule : Rule) : Input :=
  {i with
    imports := i.imports ++ [law]
    basis := {i.basis with env := {i.basis.env with rules := i.basis.env.rules ++ [rule]}}}

def Plan.encode (p : Plan) (env : Proof.Environment) : Except String Json := do
  let tasks ← Refine.assignments env p
  let jobs := (tasks.flatMap Refine.Work.requests).map fun (job, assigned) =>
    match assigned with
    | none => Codec.job job
    | some d => (Codec.job job).setObjVal! "assigned" (Protocol.encodeCertificate d)
  return Json.mkObj [
    ("claim", Protocol.encodeClaim p.claim),
    ("jobs", .arr jobs.toArray),
    ("assembly", match p with
      | .direct .. => .null
      | .assemble _ _ d => Protocol.encodeCertificate d)]

/-- This path only produces requests for untrusted search. Forward references
are excluded. Provisional rules have no executable native interpretation. -/
def requests (initial : Input) (book : Book) : Except String Json := do
  unless initial.closed do throw "module: close ambient hypotheses before exporting"
  let mut added : List (Law × Rule) := []
  let mut plans := #[]
  for p in book.programs do
    let i := added.foldl (fun curr l => curr.extend l.1 l.2) initial
    let tree ← plan i p
    let _ ← Intent.align (Intent.registry i p) p tree.jobs
    plans := plans.push (← tree.encode i.basis.env)
    added := added ++ [(p.law, ⟨p.law.id, p.law.params, p.law.statement, .anonymous⟩)]
  let i := added.foldl (fun curr l => curr.extend l.1 l.2) initial
  return Json.mkObj [("format", "alaya/obligations/1"), ("catalog", Protocol.catalog i.basis.env),
    ("plans", .arr plans)]

structure CheckedModule where
  exports : List (Law × Rule)
  report : Json

private def axiomNames (n : Name) : CoreM Json := do
  return toJson ((← collectAxioms n).toList.map Name.toString)

/-- The per-program entry point used by the module verifier. A closed
proof needs no answer list. Planning and intent reconciliation are pure,
before any declarations can be installed. -/
def review (i : Input) (p : Program) (submitted : Option (List Answer)) (out : Name) :
    Except String (Plan × MetaM (Rule × List Answer)) := do
  let tree ← plan i p
  let jobs ← Intent.align (Intent.registry i p) p tree.jobs
  let check := match submitted with
    | none => tree.checkExplicit i.basis.env out
    | some answers =>
      let id := p.law.id
      let relevant := answers.filter fun a => a.path == id || a.path.startsWith (id ++ "/")
      tree.checkExpanded i.basis.env relevant out
  return (tree, do
    let result ← check
    certifySource i p tree jobs out
    return result)

/- The canonical printer predicts the header of a successful publication.
Only `verifyBook` installs a theorem. -/
namespace Review

def theoremName (out : Name) (p : Program) : Name :=
  out ++ Name.mkSimple ((p.law.id.splitOn "::").getLast?.getD p.law.id)

def asRule (q : Claim) (id : String) (name : Name) : Rule :=
  ⟨id, q.params, q.context.close q.target, name⟩

def ruleOf (t : Plan) (out : Name) : Rule := asRule t.claim t.claim.name out

end Review

/-- Regenerate all goals. No plan, scope, or permission set is read from
the answers. Exports become available only after the corresponding proofs
are installed and their axiom dependencies have been checked. -/
def verifyBook (initial : Input) (book : Book) (submitted : Option (List Answer)) (out : Name) :
    MetaM CheckedModule := do
  unless initial.closed do throwError "module: close ambient hypotheses before exporting"
  let mut added : List (Law × Rule) := []
  let mut reports := #[]
  let mut published := []
  for answer in submitted.getD [] do
    unless book.programs.any (fun p => answer.path == p.law.id || answer.path.startsWith (p.law.id ++ "/")) do
      throwError "coverage: foreign requirement {answer.path}"
  for p in book.programs do
    let i := added.foldl (fun curr l => curr.extend l.1 l.2) initial
    let id := p.law.id
    let name := Review.theoremName out p
    let (tree,action) ← match review i p submitted name with
      | .ok t => pure t
      | .error e => throwError "{p.law.id} / {e}"
    let (r,complete) ← action
    let used := (complete.flatMap (·.evidence.dependencies) ++ tree.dependencies).eraseDups
    let exported := book.exports.contains id
    reports := reports.push <| Json.mkObj [
      ("theorem", id), ("exported", exported), ("required", toJson tree.jobs.size),
      ("dependencies", toJson (used.filter fun s => !s.startsWith "§/")),
      ("axioms", ← axiomNames name), ("package_axioms", ← axiomNames (name ++ `complete)),
      ("program_axioms", ← axiomNames (name ++ `accounted))]
    added := added ++ [(p.law, r)]
    if exported then published := (p.law, r) :: published
  return ⟨published.reverse, Json.mkObj [("ok", true), ("module", book.moduleId),
    ("theorems", .arr reports)]⟩

def checkBook (initial : Input) (book : Book) (answers : List Answer) (out : Name) :
    MetaM CheckedModule :=
  verifyBook initial book (some answers) out

def readBook (ir : String) : MetaM Book := do
  match (Json.parse ir).bind Codec.book with
  | .ok a => pure a
  | .error e => throwError "program: {e}"

/-- Fixed program input only. There is no source of solver proposals. -/
def explicitBook (initial : Input) (ir : String) (out : Name) : MetaM CheckedModule := do
  verifyBook initial (← readBook ir) none out

def fromWire (initial : Input) (ir receipt : String) (out : Name) : MetaM CheckedModule := do
  let book ← readBook ir
  let answers ← match (Json.parse receipt).bind Codec.answers with
    | .ok a => pure a
    | .error e => throwError "evidence: {e}"
  checkBook initial book answers out

end Alaya.Language
