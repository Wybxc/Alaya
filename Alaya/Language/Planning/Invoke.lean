import Alaya.Language.Planning.Build

namespace Alaya.Language
open Alaya Alaya.Proof

/-- Use the same view for top-level theorems, local lemmas, and IHs.
Only structurally smaller references can see recursion permissions. -/
structure Called where
  proposition : Raw
  proof : StepId
  preconditions : Nat
  witness : Bool

def stripPremises (p : Raw) : Nat × Raw :=
  match p with
  | .app (.app (.const "Imp" []) _) q =>
    let (n, r) := stripPremises q
    (n + 1, r)
  | _ => (0, p)

def removeAt (xs : List α) (i : Nat) := xs.take i ++ xs.drop (i + 1)

namespace Focus

private def viaHyp (f : Focus) (c : Invocation) (law : Law) (index : Nat)
    (key : Option Nat := none) : Build Called := do
  unless c.types == (List.range law.params).map RawTy.param do
    throw s!"instantiation: local type arguments of {c.id}"
  unless c.arguments.length == law.args.length do throw s!"arity: {c.id}"
  let args := match key with
    | some i => removeAt c.arguments i
    | none => c.arguments
  let some p := f.ctx.hypotheses[index]? | throw s!"scope: stale reference {c.id}"
  let goal ← liftResult (specialize p args)
  let proof ← f.applyProof (← f.emit (.hyp index)) args
  return ⟨goal, proof, law.requires.length, law.result.isSome⟩

/-- Match the declared position against an actual field of this branch.
Even a fully specialized application cannot name its own proof. -/
def selects (c : Invocation) (r : RecRef) : Bool :=
  r.law.id == c.id && r.law.decreases.any fun i => c.arguments[i]? == some r.subject

def structural (f : Focus) (id : String) : Bool :=
  id == f.current || f.inductionId == some id

def resolve (f : Focus) (c : Invocation) : Build Called := do
  let args ← c.arguments.mapM f.read
  let c := {c with arguments := args}
  if f.structural c.id then
    let some r := f.smaller.find? (selects c)
      | throw s!"decreases: {c.id} requires a recursive field of this branch"
    return ← f.viaHyp c r.law r.index r.law.decreases
  if let some l := f.locals.find? (·.law.id == c.id) then
    return ← f.viaHyp c l.law l.index
  f.accessible c.id
  let (p, h) ← f.useRule c
  if let some law := f.input.imports.find? (·.id == c.id) then
    unless args.length == law.args.length do throw s!"arity: {c.id}"
    return ⟨p, h, law.requires.length, law.result.isSome⟩
  let (n, q) := stripPremises p
  return ⟨p, h, n, (binder "Exists" q).isOk⟩

def discharge (f : Focus) (site : Site) (hint : Hint) (c : Called) :
    Build (Raw × StepId) := do
  unless hint.proofs.isEmpty || hint.proofs.length == c.preconditions do
    throw s!"evidence: {f.path} expects {c.preconditions} precondition proofs"
  let mut p := c.proposition
  let mut h := c.proof
  for i in [:c.preconditions] do
    let (required, remaining) ← liftResult (binaryArgs "Imp" p)
    let proof ← f.need site s!"pre{i}" required (hint.forPremise i)
    h ← f.emit (.apply h proof)
    p := remaining
  return (p, h)

def grant (f : Focus) (name : String) (prop : Raw) (proof : StepId)
    (k : Focus → Build StepId) : Build StepId := do
  let branch ← f.extend (.assumption prop) (some name) k
  f.cut prop proof branch

/-- An arbitrary witness enters the continuation. Its type, postcondition
and permitted scope are all recovered from the callee's statement. -/
def obtain (f : Focus) (name : String) (prop : Raw) (proof : StepId)
    (k : Focus → Build StepId) : Build StepId := do
  let (ty, body) ← liftResult (binder "Exists" prop)
  let arm ← f.introduce (.variableOf ty) none fun g =>
    g.introduce (.assumption body) (some name) fun t =>
      k {t with slots := .var 0 :: t.slots}
  let rule ← f.reference ⟨"proof.obtain", [ty], [.lam ty body, f.goal]⟩
  let premise := all ty (binary "Imp" body (shift 1 0 f.goal))
  let target := binary "Imp" prop (binary "Imp" premise f.goal)
  let usable ← f.emit (.convert target rule 4096)
  f.emit (.apply (← f.emit (.apply usable proof)) arm)

/-- A public call consumes its contract directly even when there are no
premises. The executable linker marks the imported IDs independently of
author hints. Structural calls use the checked induction hypotheses. -/
def checkImport (f : Focus) (inv : Invocation) (hint : Hint) : Build Unit := do
  if f.input.external.contains inv.id then
    if let some ids := hint.usingOnly then
      unless ids.contains inv.id do
        throw s!"permission: public call {inv.id} is not allowed"
      f.checkPolicy ids
    f.accessible inv.id
    let _ ← liftResult (lookupRule f.input.basis.env inv.id)

def call (f : Focus) (site : Site) (name : String) (inv : Invocation) (hint : Hint)
    (k : Focus → Build StepId) : Build StepId := do
  f.checkImport inv hint
  let c ← f.resolve inv
  let (prop, h) ← f.discharge site hint c
  if c.witness then f.obtain name prop h k else f.grant name prop h k

def finish (f : Focus) (site : Site) (value : Option Raw) (hint : Hint) :
    Build StepId := do
  match value, f.witness with
  | some v, true =>
    let value ← f.read v
    let (ty, body) ← liftResult (binder "Exists" f.goal)
    unless (← f.typeOf value) == ty do throw "witness: wrong return type"
    let h ← f.need site "return" (openBinder value 0 0 body) hint
    f.emit (.witness f.goal value h)
  | none, false => f.need site "post" f.goal hint
  | none, true => throw "witness: missing return"
  | some _, false => throw "witness: unexpected value in Unit proof"

end Focus
end Alaya.Language
