import Svr.Semantics.Call

/-! A step fetches exactly one statement or terminator from the indexed
graph. The trace records the actual locations used by that instruction.
Marking a proof point never changes evaluation. -/
namespace Svr.Semantics
open Svr.Rust

private def changeStorage (pc : Point) (refs : Refs) (place : Local) (live : Bool) : Decode Action := do
  modify fun f => {f with storage := f.storage.change place live}
  let kept := match place, live with
    | .pointer _, false => refs
    | _, _ => forget refs place
  return .jump (← nextEdge pc kept)

private def borrowAddress (b : Body) (refs : Refs) (holder : Nat) (src : Place) (width : Nat) :
    Decode Nat := do
  let storage := (← get).storage
  let base ← address storage refs src width
  if width == 0 || base + width > b.slots.length then throw "invalid borrowed range"
  storage.register holder
  storage.check base width true
  return base

private def statement (b : Body) (p : Point) (refs : Refs) (s : Statement) : Decode Action := do
  let pc : Point := ⟨p.block, p.statement + 1⟩
  match s with
  | .nop | .marker => return .jump (← nextEdge pc refs)
  | .live place => changeStorage pc refs place true
  | .dead place => changeStorage pc refs place false
  | .assign dest es =>
    let xs ← es.mapM (operand b refs)
    let base ← locate b refs .write dest xs.length
    return .assign base ((b.slots.drop base).take xs.length) (.fields xs) (← nextEdge pc refs)
  | .arithmetic dst op lhs rhs flag =>
    let a ← operand b refs lhs
    let b' ← operand b refs rhs
    let width := if flag then 2 else 1
    let base ← locate b refs .write dst width
    let types := (b.slots.drop base).take width
    if flag && types[1]? != some ⟨0,1⟩ then throw "expected a boolean overflow flag"
    return .assign base types (.arithmetic op a b' flag) (← nextEdge pc refs)
  | .borrow h src w =>
    let base ← borrowAddress b refs h src w
    emit (.reserve p h src base w)
    return .jump (← nextEdge pc (install refs ⟨.borrowed p, h, base, w⟩))
  | .raw h src =>
    if src.holder.isNone then throw "raw pointer without a source loan"
    let base ← borrowAddress b refs h src 1
    emit (.seal h src base)
    return .jump (← nextEdge pc (install refs ⟨.raw h, h, base, 1⟩))
  | .recover src dst =>
    emit (.recover src dst)
    return .jump (← nextEdge pc (← relocate (← get).storage refs src dst none))
  | .transfer src dst =>
    emit (.transfer src dst none)
    return .jump (← nextEdge pc (← relocate (← get).storage refs src dst none))

private def terminator (b : Body) (refs : Refs) (t : Terminator) : Decode Action := do
  let storage := (← get).storage
  let edge := fun i => Edge.mk ⟨⟨i,0⟩, refs, storage⟩ []
  match t with
  | .ret => finish b refs
  | .unreachable => return .fault
  | .jump i => return .jump (edge i)
  | .assert test i => return .guard (← operand b refs test) (edge i)
  | .switch test cases other =>
    return .switch (← operand b refs test) (cases.map fun (v,i) => (v, edge i)) (edge other)
  | .call slot args dst i => bindCall b refs slot args dst i

private def instruction (b : Body) (c : Control) : Decode Action := do
  let some block := b.cfg.blocks[c.pc.block]? | throw s!"unknown basic block bb{c.pc.block}"
  if c.pc.statement == block.statements.length then
    terminator b c.refs block.terminator
  else
    let some s := block.statements[c.pc.statement]? | throw "unknown statement"
    statement b c.pc c.refs s

private def decode (b : Body) (c : Control) : Except String (Action × Events) := do
  let (a, state) ← (instruction b c).run {storage := c.storage}
  return (a, state.events)

/-- The decoded instruction fixes the types of all fields it writes. Calls
use the input layout at the statically resolved import slot. -/
def Action.compatible (b : Body) : Action → Prop
  | .ret _ types | .assign _ types _ _ => Representable types
  | .call slot args _ => b.imports[slot]?.map (fun l => l.inputs.length) = some args.length
  | _ => True

instance (b : Body) (a : Action) : Decidable (a.compatible b) := by
  cases a <;> simp only [Action.compatible, Representable] <;> infer_instance

def fetch (b : Body) (c : Control) : Except String (Action × Events) := do
  let (a, es) ← decode b c
  unless a.compatible b do throw "unrepresentable scalar layout or invalid call arity"
  return (a, es)

theorem fetch_compatible {b : Body} {c : Control} {a : Action} {es : Events}
    (found : fetch b c = .ok (a,es)) : a.compatible b := by
  cases h : decode b c with
  | error => simp [fetch, h, Bind.bind, Except.bind] at found
  | ok pair =>
    rcases pair with ⟨x, events⟩
    by_cases valid : x.compatible b
    · simp [fetch, h, valid, Bind.bind, Except.bind, Pure.pure, Except.pure] at found
      exact found.1 ▸ valid
    · simp [fetch, h, valid, Bind.bind, Except.bind] at found

abbrev Transition := Option (Events × Config)

def follow (events : Events) (image : Image) (s : Store) (k : Stack) (edge : Edge) : Transition :=
  some (events ++ edge.events, .running image edge.target s k)

def advance (image : Image) (s : Store) (k : Stack) (events : Events) : Action → Transition
  | .fault => none
  | .ret xs types => do
    return (events, .returning (← materialize s xs types) k)
  | .jump e => follow events image s k e
  | .assign base types rhs e => do
    let fields ← rhs.store s types
    follow events image (update s base types.length fields) k e
  | .guard p e => if p.eval s = 1 then follow events image s k e else none
  | .switch p cases other => (select (p.eval s) cases (some other)).bind (follow events image s k)
  | .call slot args d => do
    let callee ← image.targets[slot]?
    let fields ← materialize s args callee.body.cfg.layout.inputs
    return (events, start callee fields (⟨image,s,d⟩ :: k))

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

/-- A marker is erased before building an action. This equality includes
all storage effects, successor control and the emitted event list. -/
theorem marker_skip (b : Body) (p : Point) (refs : Refs) :
    statement b p refs .marker = statement b p refs .nop := rfl

end Svr.Semantics
