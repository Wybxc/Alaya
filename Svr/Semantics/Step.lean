import Svr.Semantics.Call

/-! A step fetches exactly one statement or terminator from the indexed
graph. The trace records the actual locations used by that instruction.
Marking a proof point never changes evaluation. -/
namespace Svr.Semantics
open Svr.Rust

def enter (b : Body) (c : Control) : Decode Refs := do
  let ends := (b.cfg.loans.filter (·.ends.contains c.pc)).map (·.id)
  if !ends.isEmpty then emit (.expire ends)
  for loan in b.cfg.loans do
    if loan.activation == some c.pc then emit (.activate loan.id)
  return c.refs.filter fun r => match r.origin with
    | .loan id => !ends.contains id
    | _ => true

private def statement (b : Body) (p : Point) (refs : Refs) (s : Statement) : Decode Action := do
  let next := fun rs => Edge.mk ⟨⟨p.block, p.statement + 1⟩, rs⟩ []
  match s with
  | .nop => return .jump (next refs)
  | .marker i visible => return .marker i visible (next refs)
  | .assign dest es =>
    let xs ← es.mapM (operand b refs)
    let base ← locate b refs .write dest xs.length
    return .assign base ((b.slots.drop base).take xs.length) xs (next refs)
  | .borrow id h src w =>
    let some loan := b.cfg.loans[id]? | throw "borrow without compiler loan"
    unless loan.issued == p do throw "borrow at the wrong program point"
    let base ← address refs src w
    emit (.reserve id h src base w loan.activation.isNone)
    return .jump (next (⟨.loan id, h, base, w⟩ :: refs))
  | .raw h src =>
    let base ← address refs src 1
    emit (.seal h src base)
    return .jump (next (⟨.projection h, h, base, 1⟩ :: refs))
  | .recover src dst =>
    emit (.recover src dst)
    return .jump (next (← relocate refs src dst none))
  | .transfer src dst =>
    emit (.transfer src dst none)
    return .jump (next (← relocate refs src dst none))

private def terminator (b : Body) (refs : Refs) (t : Terminator) : Decode Action := do
  let edge := fun i => Edge.mk ⟨⟨i,0⟩, refs⟩ []
  match t with
  | .ret => finish b refs
  | .unreachable => return .fault
  | .jump i => return .jump (edge i)
  | .assert test i => return .guard (← operand b refs test) (edge i)
  | .switch test cases other =>
    return .switch (← operand b refs test) (cases.map fun (v,i) => (v, edge i)) (edge other)
  | .call slot args dst i => bindCall b refs slot args dst i

def fetch (b : Body) (c : Control) : Except String (Action × Events) :=
  StateT.run (s := []) do
    let some block := b.cfg.blocks[c.pc.block]? | throw s!"unknown basic block bb{c.pc.block}"
    let refs ← enter b c
    if c.pc.statement == block.statements.length then
      terminator b refs block.terminator
    else
      let some s := block.statements[c.pc.statement]? | throw "unknown statement"
      statement b c.pc refs s

abbrev Transition := Option (Events × Config)

def follow (events : Events) (image : Image) (s : Store) (k : Stack) (edge : Edge) : Transition :=
  some (events ++ edge.events, .running image edge.target s k)

def advance (image : Image) (s : Store) (k : Stack) (events : Events) : Action → Transition
  | .fault => none
  | .ret xs types =>
    let r := values s xs
    if xs.length = types.length ∧ fits r 0 types then some (events, .returning r k) else none
  | .jump e | .marker _ _ e => follow events image s k e
  | .assign base types xs e =>
    let t := update s base xs.length (values s xs)
    if types.length = xs.length ∧ fits t base types then follow events image t k e else none
  | .guard p e => if p.eval s = 1 then follow events image s k e else none
  | .switch p cases other => (select (p.eval s) cases (some other)).bind (follow events image s k)
  | .call slot args d => do
    let callee ← image.targets[slot]?
    return (events, start callee (values s args) (⟨image,s,d⟩ :: k))

def step : Config → Transition
  | .running image c s k => do
    let (a, events) ← (fetch image.body c).toOption
    advance image s k events a
  | .returning _ [] => none
  | .returning r (f :: k) => do
    let e ← f.delivery.resume.choose r
    follow [] f.caller (publish r f.locals f.delivery.writes) k e

def Step (c : Config) (events : Events) (d : Config) : Prop := step c = some (events,d)

theorem deterministic {c d d' : Config} {es es' : Events} (h : Step c es d) (h' : Step c es' d') :
    es = es' ∧ d = d' :=
  Prod.mk.inj (Option.some.inj (h.symm.trans h'))

theorem marker_skip (i : Image) (s : Store) (k : Stack) (es : Events) (n : Nat)
    (visible : List Place) (e : Edge) :
    advance i s k es (.marker n visible e) = advance i s k es (.jump e) := rfl

end Svr.Semantics
