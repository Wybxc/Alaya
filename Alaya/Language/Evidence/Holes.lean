import Alaya.Language.Evidence.Refine

/-! Expected propositions flow down proof expressions. If an intermediate
proposition is ambiguous an author can always write hole(P), or replace
the hole by a complete proof. There is no fallback to solving a parent. -/
namespace Alaya.Language.Refine
open Alaya Alaya.Proof Alaya.Evidence

private def backward (env : Proof.Environment) (q : Claim) (v : View)
    (table : Known) (b : Binding) : Option Known := do
  let goal := known table b.name
  match b.head, b.args with
  | .trans, [a,c] =>
    let (t,x,z) ← (equation (← goal)).toOption
    if let some p := known table a then
      let (_,_,y) ← (equation p).toOption
      return [(c, equality t y z)]
    let (_,y,_) ← (equation (← known table c)).toOption
    return [(a, equality t x y)]
  | .symm, [a] =>
    let (t,x,y) ← (equation (← goal)).toOption
    return [(a, equality t y x)]
  | .both, [a,c] =>
    let (x,y) ← (binaryArgs "And" (← goal)).toOption
    return [(a,x),(c,y)]
  | .modusPonens, [a,c] =>
    if let some p := known table a then
      return [(c,(← (binaryArgs "Imp" p).toOption).1)]
    return [(a,binary "Imp" (← known table c) (← goal))]
  | .transport, [a,c] =>
    if let some p := known table a then
      return [(c,(← (equation p).toOption).2.2)]
    return [(a,equality .prop (← goal) (← known table c))]
  | .introduce, [a] =>
    let p ← goal
    if let .ok (_,body) := binder "Forall" p then return [(a,body)]
    return [(a,(← (binaryArgs "Imp" p).toOption).2)]
  | .funext, [a] =>
    let (.arr _ cod, .lam _ x, .lam _ y) ← (equation (← goal)).toOption | none
    return [(a, equality cod x y)]
  | .witness p x, [a] =>
    let (_,body) ← (binder "Exists" p).toOption
    return [(a, openBinder x 0 0 body)]
  | .eliminate result, [a,c] =>
    let (ty,body) ← (binder "Exists" (← known table a)).toOption
    return [(c, all ty (binary "Imp" body (shift 1 0 result)))]
  | .congr, [a,c] =>
    let (_, .app f x, .app g y) ← (equation (← goal)).toOption | none
    return [(a, equality (← typeOf env q v f) f g), (c, equality (← typeOf env q v x) x y)]
  | .rewrite dir path before after, [a] =>
    let (x,_) ← (replaceAt before path before).toOption
    let (y,_) ← (replaceAt after path after).toOption
    let ty ← typeOf env q v x
    return [(a, if dir == .forward then equality ty x y else equality ty y x)]
  | _, _ => return []

private def propagate (env : Proof.Environment) (job : Obligation)
    (vs : Views) (e : Expression) : Except String Known := do
  let mut table := [(e.result, job.claim.target)]
  for b in e.lets do
    let v ← find vs b.within
    if let some p := infer env job.claim e v table b then
      table := (b.name,p) :: table
  for b in e.lets.reverse do
    let v ← find vs b.within
    let inferred := (backward env job.claim v table b).getD []
    for (name,p) in inferred do
      unless (known table name).isSome do table := (name,p) :: table
  return table

structure Hole where
  binding : Binding
  job : Obligation

inductive Work where
  | search (goal : Obligation)
  | fixed (goal : Obligation) (derivation : Proof.Certificate)
  | refine (expression : Expression) (gaps : List Hole)

/-- Search input and any already determined proposals. Only genuine
holes lack an assigned proof. -/
def Work.requests : Work → List (Obligation × Option Proof.Certificate)
  | .search o => [(o,none)]
  | .fixed o d => [(o,some d)]
  | .refine _ gaps => gaps.map fun h => (h.job,none)

def make (env : Proof.Environment) (job : Obligation) : Except String Work := do
  let some author := job.authored | return .search job
  -- A complete proof of an unintroduced judgment is already in the
  -- checker's value context. Alaya checks *all* its rules and scopes.
  if author.judgment && !author.expression.lets.any (fun b =>
      match b.head with | .hole _ => true | _ => false) then
    return .fixed job (← elaborate author.expression)
  let (vs,e) ← prepare job author
  let gaps := e.lets.filter fun b => match b.head with | .hole _ => true | _ => false
  if gaps.isEmpty then return .fixed job (← elaborate e)
  let knownTypes ← propagate env job vs e
  let .ok registry := env.registry job.claim | throw "evidence: invalid declarations"
  let mut holes := []
  for b in gaps, n in [:gaps.length] do
    let v ← find vs b.within
    let .hole expected := b.head | throw "evidence: expected a hole"
    let some target := expected.or (known knownTypes b.name)
      | throw s!"evidence: ambiguous hole {b.name}, supply hole(proposition)"
    let name := job.path ++ s!"/hole{n}"
    let allowed := author.forHole job.claim.allowed
    let claim := {job.claim with name, context := v.ctx, target, allowed}
    let _ ← (v.ctx.check registry.resolver claim.params target).mapError Wire.diagnostic
    let next := {job with claim, path := name, role := "hole", facts := v.names, authored := none}
    holes := Hole.mk b next :: holes
  return .refine e holes.reverse

def work (env : Proof.Environment) (job : Obligation) : Except String Work :=
  (make env job).mapError fun msg =>
    s!"{job.site.line}:{job.site.column}: {job.path}: {msg}"

end Alaya.Language.Refine
