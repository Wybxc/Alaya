import Svr.Rust
import Svr.Program.Function
import LifetimeLogic.Permissions

/-! Resolve a finite control-flow graph to the common program semantics.
Traversal is path-sensitive. At a join two predecessors may have different
loans. A reference is lowered to a scalar slot only after permission replay. -/
namespace Svr.Program
open Svr.Rust LifetimeLogic

inductive Request where
  | auto
  | hole
  | exact (fact : Operand)
  | rule (name : String) (args : List Operand) (premises : List (Option Operand))
  deriving Lean.ToExpr

structure Script where
  point : Point
  steps : List (Option Operand × Request)
  deriving Lean.ToExpr

structure Translation where
  cfg : CFG
  library : List Layout
  proofs : List Script
  deriving Lean.ToExpr

namespace Translation

private def slots (t : Translation) :=
  t.cfg.layout.inputs ++ t.cfg.layout.outputs ++ t.cfg.locals

private def pointValid (t : Translation) (p : Point) : Bool :=
  match t.cfg.blocks[p.block]? with
  | some b => p.statement ≤ b.statements.length
  | none => false

private def statement (t : Translation) (p : Point) : Option Statement := do
  let b ← t.cfg.blocks[p.block]?
  b.statements[p.statement]?

/-- Rust checks initialization of executable reads. Proof terms are erased
before that check, so the same guarantee must also hold in the replay. -/
private structure Frame where
  live : Permissions
  initialized : List Nat
  visible : Option (List Place) := none

private def Frame.written (f : Frame) (base width : Nat) : Frame :=
  {f with initialized := (List.range width).map (base + ·) ++ f.initialized}

private def Frame.require (f : Frame) (base width : Nat) : Except String Unit := do
  for i in [:width] do
    unless f.initialized.contains (base+i) do throw s!"uninitialized slot {base+i}"

private def check (t : Translation) : Except String Frame := do
  if t.cfg.blocks.isEmpty then throw "missing entry block"
  for b in t.cfg.blocks, i in [:t.cfg.blocks.length] do
    for n in b.terminator.successors do
      if n ≥ t.cfg.blocks.length then throw s!"unknown basic block bb{n}"
    for stmt in b.statements, j in [:b.statements.length] do
      let p : Point := ⟨i,j⟩
      match stmt with
      | .marker k _ =>
        let some script := t.proofs[k]? | throw "missing proof script"
        unless script.point == p do throw "detached proof marker"
      | .borrow k .. =>
        let some loan := t.cfg.loans[k]? | throw "borrow without compiler loan"
        unless loan.issued == p do throw "missing borrow at reservation"
      | _ => pure ()
  let sig := t.cfg.layout
  let mut ps := []
  for r in sig.roots do
    unless r.holder > 0 && r.base + r.width ≤ sig.inputs.length do
      throw "invalid input loan"
    ps ← Permissions.grant ps (.input r.holder) r.holder none r.base r.width true
  let tail := sig.tail
  if tail.length > sig.outputs.length ||
      tail.filterMap (sig.inputs[·]?) != sig.outputs.drop sig.resultWidth then
    throw "invalid final-value layout"
  if sig.returnsRef then
    let [r] := sig.roots | throw "expected a unique returned owner"
    unless sig.resultWidth == 1 && sig.outputs.head? == some ⟨0, r.width - 1⟩ do
      throw "invalid returned projection"
    let owner := (sig.inputs.drop r.base).take r.width
    unless owner.all (fun ty => some ty == owner.head?) do
      throw "incompatible fields in returned owner"
  for loan in t.cfg.loans, i in [:t.cfg.loans.length] do
    unless loan.id == i && loan.ends.all t.pointValid do throw "invalid loan or NLL endpoint"
    let some (.borrow index ..) := t.statement loan.issued | throw "missing borrow at reservation"
    unless index == i do throw "reservation does not match loan"
    unless loan.ends.Nodup do throw "repeated loan endpoint"
    if let some p := loan.activation then
      unless t.pointValid p do throw "invalid loan activation"
  for script in t.proofs, i in [:t.proofs.length] do
    let some (.marker index _) := t.statement script.point | throw "detached proof marker"
    unless index == i && !script.steps.isEmpty do throw "missing or ambiguous proof script"
  return { live := ps, initialized := List.range sig.inputs.length }

private def enter (t : Translation) (ps : Frame) (p : Point) :
    Except String Frame := do
  let mut live ← Permissions.expire ps.live ((t.cfg.loans.filter (·.ends.contains p)).map (·.id))
  for loan in t.cfg.loans do
    if loan.activation == some p then live ← Permissions.activate live loan.id
  return {ps with live}

private def address (t : Translation) (ps : Frame) (p : Place) (width : Nat)
    (exclusive : Bool := true) :
    Except String Nat := do
  let resolve := if exclusive then Permissions.access else Permissions.read
  let (_, span) ← resolve ps.live p.holder p.offset width
  if span.base + width > t.slots.length then throw "invalid place outside the frame"
  return span.base

private def source (t : Translation) (ps : Frame) (p : Place) (width : Nat)
    (exclusive : Bool := true) :
    Except String Nat := do
  let base ← t.address ps p width exclusive
  ps.require base width
  return base

private def read (t : Translation) (ps : Frame) : Operand → Except String Scalar
  | .num n => pure (.num n)
  | .read p => do
    let base ← t.source ps p 1 false
    unless ps.visible.all (·.contains p) do throw "moved or out-of-scope place in proof!"
    return .slot base
  | .bin op a b => do return .bin op (← t.read ps a) (← t.read ps b)

private def mark (t : Translation) (ps : Frame) (p : Point) (i : Nat) :
    Except String (Code → Code) := do
  let some script := t.proofs[i]? | throw "missing proof script"
  unless script.point == p do throw "proof at the wrong program point"
  let mut prior : List Scalar := []
  let mut result := id
  for (goal, method) in script.steps do
    let cut ← goal.mapM (t.read ps)
    let how : Method ← match method with
      | .auto => pure .auto
      | .hole => pure .hole
      | .rule name args premises => do
        let hypotheses ← premises.mapM (fun p => p.mapM (t.read ps))
        unless hypotheses.all (fun f => f.all prior.contains) do throw "unknown proof premise"
        pure (.rule name (← args.mapM (t.read ps)) hypotheses)
      | .exact fact => do
        let claim ← t.read ps fact
        unless prior.contains claim && cut.all (· == claim) do throw "invalid local proof reference"
        pure (.exact claim)
    if let some e := cut then prior := e :: prior
    result := result ∘ Code.proof p how cut
  return result

private def lowerStatement (t : Translation) (ps : Frame) (p : Point) (stmt : Statement) :
    Except String (Frame × (Code → Code)) := do
  let frame ← t.enter ps p
  match stmt with
  | .nop => return (frame, id)
  | .marker i visible =>
    return (frame, ← t.mark {frame with visible := some visible} p i)
  | .assign dst values =>
    let base ← t.address frame dst values.length
    let types := (t.slots.drop base).take values.length
    let xs ← values.mapM (t.read frame)
    return (frame.written base xs.length, if xs.isEmpty then id else Code.assign base types xs)
  | .borrow i holder src width =>
    let some loan := t.cfg.loans[i]? | throw "borrow without compiler loan"
    unless loan.issued == p do throw "borrow at the wrong program point"
    let _ ← t.source frame src width
    let granted ← Permissions.grant frame.live (.loan i) holder src.holder src.offset width
      loan.activation.isNone
    return ({frame with live := granted}, id)
  | .raw holder src =>
    let some parent := src.holder | throw "raw pointer without a source loan"
    let _ ← t.source frame src 1
    let sealed ← Permissions.grant frame.live (.projection holder) holder (some parent) src.offset 1 false
    return ({frame with live := sealed}, id)
  | .recover src dst => return ({frame with live := ← Permissions.recover frame.live src dst}, id)
  | .transfer src dst => return ({frame with live := ← Permissions.transfer frame.live src dst}, id)

private def finish (t : Translation) (ps : Frame) : Except String Code := do
  let sig := t.cfg.layout
  let base := sig.inputs.length
  let mut result := Code.ret base
  if !sig.roots.isEmpty then
    result := .assign (base + sig.resultWidth) (sig.outputs.drop sig.resultWidth)
      (sig.tail.map Scalar.slot) result
  if sig.returnsRef then
    let [r] := sig.roots | throw "ambiguous returned loan"
    let (_, view) ← Permissions.access ps.live (some 0) 0 1
    let returned ← Permissions.lookup ps.live 0
    unless returned.view.width == 1 && r.base ≤ view.base && view.base < r.base + r.width do
      throw "returned loan escapes its owner"
    -- The only live loans at return must be the chain transferred to the caller.
    let mut chain := some returned.token
    for p in ps.live do
      unless chain == some p.token && p.ready do throw "unrelated live loan on return"
      chain := p.parent
    unless chain.isNone do throw "missing returned owner"
    result := .assign base (sig.outputs.take 1) [.num (view.base - r.base)] result
  else
    ps.require base sig.resultWidth
    for p in ps.live do
      match p.token with
      | .input _ => pure ()
      | _ => throw "unresolved local loan at return"
  return result

private structure Traversal where
  remaining : Nat
  visited : List Nat

private abbrev Gen := StateT Traversal (Except String)

private def spend (index n : Nat) : Gen Unit := do
  let state ← get
  if state.remaining < n then throw "MIR exceeds the finite path budget"
  set (⟨state.remaining - n, index :: state.visited⟩ : Traversal)

private def call (t : Translation) (ps : Frame) (target : Nat) (args : List Argument)
    (dest : Destination) (next : Frame → Gen Code) : Gen Code := do
  let some callee := t.library[target]? | throw "unknown, recursive or forward call"
  let mut xs := []
  let mut borrowed : List (Nat × Nat × Nat) := []
  let mut roots := callee.roots
  for a in args do
    match a with
    | .value e => xs := xs ++ [← t.read ps e]
    | .mutable h w =>
      let r :: rs := roots | throw "unexpected reference argument"
      unless r.base == xs.length && r.width == w do throw "incompatible loan argument"
      let base ← t.source ps ⟨some h, 0⟩ w
      if borrowed.any (fun (_, b, n) => Span.overlaps ⟨b,n⟩ ⟨base,w⟩) then
        throw "overlapping mutable arguments"
      unless (t.slots.drop base).take w == (callee.inputs.drop r.base).take w do
        throw "incompatible borrowed type"
      roots := rs
      borrowed := borrowed ++ [(h, base, w)]
      xs := xs ++ (List.range w).map (fun i => Scalar.slot (base + i))
  unless xs.length == callee.inputs.length && roots.isEmpty do throw "incompatible call signature"
  let width := callee.outputs.length
  if borrowed.isEmpty then
    let .value dst := dest | throw "unexpected returned reference"
    let base ← t.address ps dst width
    unless (t.slots.drop base).take width == callee.outputs do throw "incompatible call signature"
    return .call target xs base width (← next (ps.written base width))
  -- Use temporaries for the simultaneous value and final-state outputs.
  let temp := t.slots.length
  let mut deliver := id
  let mut offset := temp + callee.resultWidth
  for (_, base, w) in borrowed do
    let vals := (List.range w).map (fun i => Scalar.slot (offset+i))
    deliver := deliver ∘ Code.assign base ((t.slots.drop base).take w) vals
    offset := offset + w
  let after ← match dest with
    | .reference dst => do
      let [(src, _, w)] := borrowed | throw "ambiguous returned reference"
      unless callee.returnsRef do throw "unexpected returned reference"
      let mut k := Code.fail
      for i in [:w] do
        let narrowed ← Permissions.transfer ps.live src dst (some ⟨i, 1⟩)
        k := .branch (.bin .eq (.slot temp) (.num i)) (← next {ps with live := narrowed}) k
      pure k
    | .value dst => do
      if callee.returnsRef then throw "lost returned reference"
      let w := callee.resultWidth
      let base ← t.address ps dst w
      unless (t.slots.drop base).take w == callee.outputs.take w do throw "incompatible return type"
      let k ← next (ps.written base w)
      pure (if w == 0 then k else Code.assign base (callee.outputs.take w)
        ((List.range w).map fun i => Scalar.slot (temp+i)) k)
  return .call target xs temp width (deliver after)

private def visit (t : Translation) : Nat → Nat → Frame → Gen Code
  | 0, _, _ => throw "cyclic MIR or path too deep"
  | fuel+1, index, ps => do
    let some b := t.cfg.blocks[index]? | throw s!"unknown basic block bb{index}"
    spend index (1+b.statements.length)
    let mut live := ps
    let mut prior := id
    for stmt in b.statements, i in [:b.statements.length] do
      let p : Point := ⟨index, i⟩
      let (after, emit) ← (t.lowerStatement live p stmt).mapError (fun e => s!"{p}: {e}")
      live := after
      prior := prior ∘ emit
    let p : Point := ⟨index, b.statements.length⟩
    let ps ← t.enter live p
    let next := fun i => t.visit fuel i ps
    let tail ← match b.terminator with
      | .ret => pure (← t.finish ps)
      | .unreachable => pure Code.fail
      | .jump target => next target
      | .assert test target => do pure (Code.guard (← t.read ps test) (← next target))
      | .switch test cases fallback => do
        let key ← t.read ps test
        let mut body ← next fallback
        for (v, dest) in cases.reverse do
          body := Code.branch (.bin .eq key (.num v)) (← next dest) body
        pure body
      | .call target args dst dest => t.call ps target args dst (t.visit fuel dest)
    return prior tail

def lower (t : Translation) : Except String Code := do
  let ps ← t.check
  let (body, state) ← (t.visit (min 512 t.cfg.blocks.length) 0 ps).run ⟨16384, []⟩
  for script in t.proofs do
    unless state.visited.contains script.point.block do
      throw s!"proof! at {script.point} is unreachable in the normal control-flow graph"
  return body

end Translation
end Svr.Program
