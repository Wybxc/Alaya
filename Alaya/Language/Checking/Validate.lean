import Alaya.Language.Evidence.Splice
import Alaya.Program.Plan

namespace Alaya.Language
open Alaya Alaya.Proof Lean

/-- The proof package itself has a kernel type. It includes the root and
all obligations, including facts the final continuation never referenced. -/
def Covered {s : TypeSig} {m : TypeInterp s} (lib : Library m) : List Claim → Prop
  | [] => True
  | q :: qs => Claim.holds lib q ∧ Covered lib qs

theorem covered_iff {s : TypeSig} {m : TypeInterp s} (lib : Library m) (goals : List Claim) :
    Covered lib goals ↔ ∀ q ∈ goals, Claim.holds lib q := by
  induction goals with
  | nil => simp [Covered]
  | cons p ps ih => simp [Covered, ih]

def Plan.goals (p : Plan) := p.claim :: p.jobs.toList.map Obligation.claim

def certifyCoverage (lib : Name) (goals : List Claim) (proofs : List Name) (out : Name) :
    MetaM Unit := do
  unless goals.length == proofs.length do throwError "coverage: length mismatch"
  let mut value := mkConst ``True.intro
  for n in proofs.reverse do
    value ← Meta.mkAppM ``And.intro #[mkConst (n ++ `judgment), value]
  let type ← Meta.mkAppM ``Covered #[mkConst lib, toExpr goals]
  let package := Declaration.thmDecl {name := out, levelParams := [], type, value}
  if let .error _ := (← getEnv).toKernelEnv.addDecl (← getOptions) package then
    throwError "coverage: kernel rejected the package"
  addDecl package
  Alaya.Language.audit [out]

def Plan.matchAnswers (p : Plan) (answers : List Answer) : Except String (List Answer) := do
  let expected := p.jobs.toList.map Obligation.path
  unless expected.Nodup do throw "plan: duplicate obligation"
  unless (answers.map Answer.path).Nodup do throw "coverage: duplicate answer"
  for a in answers do
    unless expected.contains a.path do throw s!"coverage: unexpected {a.path}"
  expected.mapM fun id => do
    let some a := answers.find? (·.path == id) | throw s!"coverage: missing {id}"
    return a

/-- A single Alaya submission. Its original claim is preserved, even
when the caller exports its closure over a section. No rules are added. -/
def installRoot (env : Proof.Environment) (o : Obligation) (closeAs : Option String)
    (d : Proof.Certificate) (out : Name) : MetaM (Rule × List Answer) := do
  let tree := Plan.direct o closeAs
  let rule ← install env o.claim d tree.claim.name out
  certifyCoverage env.baseName tree.goals [out, out] (out ++ `complete)
  return (rule, [⟨o.path, d⟩])

/-- Revalidate leaves independently of each other. Only the generated
assembly may refer to the resulting private lemmas. -/
def Plan.installAll (p : Plan) (env : Proof.Environment) (completed : List Answer)
    (out : Name) : MetaM (Rule × List Answer) := do
  let sorted ← match p.matchAnswers completed with
    | .error e => throwError "{e}"
    | .ok a => pure a
  if let .direct o generalizeAs := p then
    let [answer] := sorted | throwError "coverage: expected a single root"
    return ← installRoot env o generalizeAs answer.evidence out
  let .assemble root jobs assembly := p | throwError "coverage: missing assembly"
  let deps := assembly.dependencies
  let mut rules := []
  for job in jobs, answer in sorted, i in [:jobs.size] do
    let id := internal job.path
    unless deps.contains id do throwError "coverage: disconnected leaf {job.path}"
    let name := out ++ Name.mkSimple s!"requirement{i}"
    let r ← install env job.claim answer.evidence id name
    rules := r :: rules
  let linked := {env with rules := rules ++ env.rules}
  let r ← install linked root assembly root.name out
  certifyCoverage env.baseName p.goals (out :: rules.reverse.map Rule.theoremName) (out ++ `complete)
  return (r,sorted)

def Plan.checkExpanded (p : Plan) (env : Proof.Environment) (answers : List Answer) (out : Name) :
    MetaM (Rule × List Answer) := do
  p.installAll env (← Refine.materialize env p answers out) out

def Refine.Work.fixedAnswer : Refine.Work → Except String Answer
  | .fixed o d => .ok ⟨o.path, d⟩
  | .search job | .refine _ (⟨_,job⟩ :: _) =>
    .error s!"{job.site.line}:{job.site.column}: {job.path}: unfilled hole (search disabled). Supply explicit evidence or allow solver '{job.solver}'."
  | .refine _ [] => .error "evidence: refinement lacks a request"

/-- A complete author program needs no external answer files at all.
A hole in an unreachable binding or unused assertion still fails. -/
def Plan.explicitAnswers (p : Plan) (env : Proof.Environment) : Except String (List Answer) := do
  (← Refine.assignments env p).mapM Refine.Work.fixedAnswer

def Plan.checkExplicit (p : Plan) (env : Proof.Environment) (out : Name) :
    MetaM (Rule × List Answer) := do
  let answers ← match p.explicitAnswers env with
    | .ok as => pure as
    | .error e => throwError "{e}"
  p.installAll env answers out

def Plan.check (p : Plan) (env : Proof.Environment) (answers : List Answer) (out : Name) :
    MetaM Rule := do
  return (← p.checkExpanded env answers out).1

run_meta Alaya.Language.audit [``covered_iff]

end Alaya.Language
