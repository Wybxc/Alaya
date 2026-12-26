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
  let mut previous := start
  let mut proof : Option (String × StepId) := none
  for (site, p, hint) in lines, i in [:lines.length] do
    let prop ← f.read p
    let (op, ts, x, y) ← relation prop
    unless ts == types && x == previous do throw s!"calc: gap at line {i}"
    let step ← f.need site s!"line{i}" prop hint
    if let some (left, h) := proof then
      let some j := CompositionRule.select f.input.basis.joins left op
        | throw s!"calc: missing composition rule for {left} then {op}, or ambiguous registration"
      f.accessible j.rule
      let (schema, join) ← f.useRule ⟨j.rule, types, [start, x, y]⟩
      let rel := fun id last => Raw.app (.app (.const id types) start) last
      unless schema == binary "Imp" (rel left x) (binary "Imp" prop (rel j.result y)) do
        throw s!"calc: incompatible composition theorem {j.rule}"
      let combined ← f.emit (.apply (← f.emit (.apply join h)) step)
      proof := some (j.result, combined)
    else proof := some (op, step)
    previous := y
  let some (op, h) := proof | throw "calc: empty calculation"
  unless previous == finish do throw "calc: wrong final endpoint"
  unless op == relationId do throw s!"calc: expected {relationId}, got {op}"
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

/-- Both forms of local abstraction use the same introduction and
cut. An inline block inherits its consumer's direct permissions. -/
def bindLocal (f : Focus) (d : Law) (body rest : Code) (k : Continue)
    (embedded : Bool) : Build StepId := do
  if d.id == f.current || f.locals.any (·.law.id == d.id) || f.names.contains (some d.id) ||
      f.input.basis.env.rules.any (·.id == d.id) then
    throw s!"scope: duplicate contract {d.id}"
  let mask ← if embedded then do
    let [h] := rest.users d.id | throw "scope: subproof needs one consuming expression"
    pure (some h)
  else pure none
  let child := (mask.map f.afterEvidence.restrict).getD f.afterEvidence
  let prop ← f.read d.statement
  let checked ← (child.atPath d.id).lawBody d body k
  let branch ← f.extend (.assumption prop) none fun g =>
    let blocks := if embedded then d.id :: g.boundary.blocks else g.boundary.blocks
    let g := {g with locals := ⟨d, 0⟩ :: g.locals, boundary.blocks := blocks}
    k (g.atPath "next") rest
  f.cut prop checked branch

def planCode : Nat → Continue
  | 0 => fun _ _ => throw "plan: nesting limit exceeded"
  | n+1 => fun f code => do
    let k := planCode n
    let next := fun (g : Focus) (rest : Code) => k (g.afterEvidence.atPath "next") rest
    match code with
    | .contract .. => throw "contract: the complete judgment must be the entire body"
    | .restrict _ ids body =>
      f.checkPolicy ids
      k (f.restrict {usingOnly := some ids}) body
    | .conclude site hint =>
      unless f.witness do throw "witness: a logical result requires a returning contract"
      unless hint.proofs.length == 1 do throw "witness: expected an existence proof"
      f.need site "exists" f.goal hint
    | .ret site value hint => f.finish site value hint
    | .letE _ value rest =>
      let x ← f.read value
      let _ ← f.typeOf x
      next {f with slots := x :: f.slots} rest
    | .establish site name p hint rest =>
      let prop ← f.read p
      let h ← f.need site "assert" prop hint
      f.grant name prop h (fun g => next g rest)
    | .unpack site name p hint rest =>
      unless hint.proofs.length == 1 do throw "unpack: expected one package expression"
      let prop ← f.read p
      let h ← f.need site "package" prop hint
      f.obtain name prop h (fun g => next g rest)
    | .invoke site name inv hint rest =>
      f.call site name inv hint (fun g => next g rest)
    | .eliminate site mode arms => match mode with
      | .value x => f.byValue x arms k
      | .cover r m h => f.byCover site r m h arms (fun g => k g.afterEvidence)
    | .localLaw _ d body rest => f.bindLocal d body rest k false
    | .subproof _ d body rest => f.bindLocal d body rest k true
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
  let target := input.ambient.close d.statement
  let aliases := env.rules.filter fun r => r.params == d.params && r.statement == target
  if let r :: _ := aliases then throw s!"link: direct goal alias {r.id}"
  for r in env.rules do
    if r.id.startsWith "§/" then throw "link: reserved rule ID"

/-- The signature, interpretation, open context and local definitions
come from the verifier. The public contract does not depend on a proof. -/
structure Specification where
  law : Law
  allowed : List String

namespace Specification

def claim (c : Specification) (i : Input) : Claim where
  name := c.law.id
  params := c.law.params
  definitions := i.definitions
  allowed := c.allowed
  context := i.ambient
  target := c.law.statement

/-- Pure declaration checks, independent of any program and evidence.
Structural annotations belong to implementations, not declarations. -/
def check (c : Specification) (i : Input) : Except String Unit := do
  i.check c.law
  if c.law.decreases.isSome then throw "contract: unexpected structural annotation"
  let env := i.basis.env
  let _ ← env.authorize c.allowed
  let .ok reg := env.registry (c.claim i) | throw "contract: invalid declarations"
  let _ ← (i.ambient.check reg.resolver c.law.params c.law.statement).mapError Wire.diagnostic

def job (c : Specification) (i : Input) (s : Site) (solver : String)
    (e : Alaya.Evidence.Expression) : Obligation :=
  let vars := (List.range i.ambient.vars.length).map Raw.var
  ⟨s, c.law.id, "contract", solver, [], c.claim i, some ⟨e, vars, true, none⟩⟩

end Specification

def Input.closed (i : Input) : Bool :=
  i.ambient.vars.isEmpty && i.ambient.hypotheses.isEmpty

private def compose (input : Input) (p : Program) : Except String Plan := do
  unless input.closed do throw "contract: bind the section before composing statements"
  let d := p.law
  input.check d
  let f : Focus := {
    input, path := d.id, params := d.params, current := d.id,
    goal := d.statement }
  let action ← match p.code.unopened with
    | some body => do
      if d.decreases.isSome then throw "contract: unexpected structural annotation"
      pure (Focus.planCode 2048 f body)
    | none => pure (f.lawBody d p.code (Focus.planCode 2048))
  let (conclusion, draft) ← action.run {}
  -- When a lone open judgment closes to this very telescope, Alaya's
  -- Frame.root already abstracts the variables and hypotheses. Reuse
  -- its proof directly and never register the statement as its own rule.
  if let [o] := draft.jobs.toList then
    if o.claim.context.close o.claim.target = d.statement then
      return .direct o (some d.id)
  let assembly : Proof.Certificate := ⟨draft.scopes, draft.steps, conclusion⟩
  let claim : Claim := {
    name := d.id, definitions := input.definitions, params := d.params,
    target := d.statement, allowed := draft.references.reverse }
  return .assemble claim draft.jobs assembly

/-- Identity is the base case of proof composition. Before entering
the telescope, its one obligation is exactly the full contract. -/
def plan (input : Input) (p : Program) : Except String Plan := do
  match p.code with
  | .contract site hint =>
    if hint.linked then throw "contract: specify the permission set of the fixed judgment"
    let [e] := hint.proofs | throw "contract: expected one proof expression"
    let spec : Specification := ⟨p.law, hint.usingOnly.getD input.basis.defaults⟩
    spec.check input
    return .direct (spec.job input site hint.solver e) none
  | _ => compose input p

end Svr.Proofs
