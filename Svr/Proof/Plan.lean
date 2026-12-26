import Svr.Proof.Eliminate
import Svr.Proof.Validate

namespace Svr.Proofs
open Alaya Alaya.Proof

namespace Focus

private def relation (p : Raw) : Build (String × List RawTy × Raw × Raw) := do
  let .app (.app (.const op ts) l) r := p | throw "calc: expected a binary relation"
  return (op, ts, l, r)

/-- Composition is an ordinary theorem selected by the verifier's library.
Every line is independently required, with its own using and solver policy. -/
def calculate (f : Focus) (lines : List (Site × Raw × Hint)) : Build StepId := do
  if f.witness then throw "witness: calc cannot supply a missing value"
  let (relationId, types, start, finish) ← relation f.goal
  let some (_, trans) := f.input.basis.composition.find? (·.1 == relationId)
    | throw s!"calc: missing composition rule for {relationId}"
  let mut previous := start
  let mut proof := none
  for (site, p, hint) in lines, i in [:lines.length] do
    let prop ← f.read p
    let (op, ts, x, y) ← relation prop
    unless op == relationId && ts == types && x == previous do throw s!"calc: gap at line {i}"
    let step ← f.need site s!"line{i}" prop hint
    if let some h := proof then
      let join ← f.reference ⟨trans, types, [start, x, y]⟩
      proof := some (← f.emit (.apply (← f.emit (.apply join h)) step))
    else proof := some step
    previous := y
  let some h := proof | throw "calc: empty calculation"
  unless previous == finish do throw "calc: wrong final endpoint"
  return h

def lawBody (f : Focus) (d : Law) (body : Code) (k : Continue) : Build StepId := do
  unless f.params == d.params do throw s!"scope: different type binders for {d.id}"
  let prop ← f.read d.statement
  unless (← f.typeOf prop) == .prop do throw s!"contract: invalid {d.id}"
  let g := {f with goal := prop, current := d.id, witness := d.result.isSome, smaller := []}
  if d.decreases.isSome then
    let .eliminate _ (.value subject) arms := body
      | throw "decreases: structural proof must start by matching the parameter"
    g.induction d subject arms k
  else
    g.variables (fun t =>
      (t.slotsFor d.args.length).assumptions (fun u => k u body) (d.requires.map Prod.fst))
      d.args.length

def planCode : Nat → Continue
  | 0 => fun _ _ => throw "plan: nesting limit exceeded"
  | n+1 => fun f code => do
    let k := planCode n
    let next := fun (g : Focus) (rest : Code) => k (g.atPath "next") rest
    match code with
    | .ret site value hint => f.finish site value hint
    | .letE _ value rest =>
      let x ← f.read value
      let _ ← f.typeOf x
      next {f with slots := x :: f.slots} rest
    | .establish site name p hint rest =>
      let prop ← f.read p
      let h ← f.need site "assert" prop hint
      f.grant name prop h (fun g => next g rest)
    | .invoke site name inv hint rest =>
      f.call site name inv hint (fun g => next g rest)
    | .eliminate site mode arms => match mode with
      | .value x => f.byValue x arms k
      | .cover r m h => f.byCover site r m h arms k
    | .localLaw _ d body rest =>
      if d.id == f.current || f.locals.any (·.law.id == d.id) ||
          f.input.basis.env.rules.any (·.id == d.id) then
        throw s!"scope: duplicate contract {d.id}"
      let prop ← f.read d.statement
      let checked ← (f.atPath d.id).lawBody d body k
      let branch ← f.extend (.assumption prop) none fun g =>
        next {g with locals := ⟨d, 0⟩ :: g.locals} rest
      f.cut prop checked branch
    | .calc _ lines => f.calculate lines
end Focus

/-- A caller supplies the current trusted interface separately. This
prevents a producer from reinterpreting a theorem or adding aliases. -/
def Input.check (input : Input) (d : Law) : Except String Unit := do
  let env := input.basis.env
  if d.id.isEmpty || d.id.startsWith "§/" || env.rules.any (·.id == d.id) then
    throw s!"link: invalid or duplicate ID {d.id}"
  unless (input.imports.map Law.id).Nodup do throw "link: duplicate imports"
  for law in input.imports do
    let r ← lookupRule env law.id
    unless r.params == law.params && r.statement == law.statement do
      throw s!"link: incompatible import {law.id}"
  let aliases := env.rules.filter fun r => r.params == d.params && r.statement == d.statement
  if let r :: _ := aliases then throw s!"link: direct goal alias {r.id}"
  for r in env.rules do
    if r.id.startsWith "§/" then throw "link: reserved rule ID"

def plan (input : Input) (p : Program) : Except String Plan := do
  let d := p.law
  input.check d
  let f : Focus := {
    input, path := d.id, params := d.params, current := d.id,
    goal := d.statement }
  let (conclusion, draft) ← (f.lawBody d p.code (Focus.planCode 2048)).run {}
  let assembly : Proof.Certificate := ⟨draft.scopes, draft.steps, conclusion⟩
  let claim : Claim := {
    name := d.id, definitions := input.definitions, params := d.params,
    target := d.statement, allowed := draft.references.reverse }
  return ⟨claim, draft.jobs, assembly⟩

end Svr.Proofs
