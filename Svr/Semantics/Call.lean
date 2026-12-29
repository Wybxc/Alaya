import Svr.Semantics.State

namespace Svr.Semantics
open Svr.Rust

/-- Fetch computes the storage of the successor from the actual instruction.
No proof or lifetime information is needed to reject an uninitialized read. -/
structure FetchState where
  storage : Storage
  events : Events := []

abbrev Decode := StateT FetchState (Except String)

def emit (e : Event) : Decode Unit :=
  modify fun f => {f with events := f.events ++ [e]}

def nextEdge (pc : Point) (refs : Refs) : Decode Edge := do
  return ⟨⟨pc,refs,(← get).storage⟩,[]⟩

def locate (b : Body) (refs : Refs) (kind : Access) (p : Place) (width : Nat) : Decode Nat := do
  let storage := (← get).storage
  let base ← address storage refs p width
  if base + width > b.slots.length then throw "invalid place outside the frame"
  storage.check base width (kind != .write)
  if kind == .write then
    modify fun f => {f with storage := storage.written b.slots.length base width}
  emit (.access kind p base width)
  return base

def readExpr {α : Type} (lower : α → Op) (b : Body) (refs : Refs) : PlaceExpr α → Decode Scalar
  | .num n => pure (.num n)
  | .read p => do return .slot (← locate b refs .read p 1)
  | .bin op a c => do return .bin (lower op) (← readExpr lower b refs a) (← readExpr lower b refs c)

def operand (b : Body) (refs : Refs) : Operand → Decode Scalar :=
  readExpr TestOp.toOp b refs

/-- Flatten mutable arguments in parameter order. The destination mapping
is fixed now, while the caller still holds the original references. -/
def bindCall (b : Body) (refs : Refs) (slot : Nat) (args : List Argument)
    (dest : Destination) (next : Nat) : Decode Action := do
  let some abi := b.imports[slot]? | throw "unknown, recursive or forward call"
  let mut xs := []
  let mut loans : List (Nat × Copy) := []
  let mut roots := abi.roots
  let mut offset := abi.resultWidth
  for arg in args do
    match arg with
    | .value a => xs := xs ++ [← operand b refs a]
    | .mutable h w =>
      let r :: rs := roots | throw "unexpected reference argument"
      unless r.base == xs.length && r.width == w do throw "incompatible loan argument"
      let base ← locate b refs .lend ⟨some h, 0⟩ w
      if loans.any (fun (_, c) => c.dst < base + w && base < c.dst + c.width) then
        throw "overlapping mutable arguments"
      unless (b.slots.drop base).take w == (abi.inputs.drop r.base).take w do
        throw "incompatible borrowed type"
      roots := rs
      loans := loans ++ [(h, ⟨offset, base, w⟩)]
      offset := offset + w
      xs := xs ++ (List.range w).map (fun i => Scalar.slot (base + i))
  unless xs.length == abi.inputs.length && roots.isEmpty && offset == abi.outputs.length do
    throw "incompatible call signature"
  let writes := loans.map Prod.snd
  let pc : Point := ⟨next,0⟩
  match dest with
  | .reference dst =>
    let [(src, c)] := loans | throw "ambiguous returned reference"
    unless abi.returnsRef do throw "unexpected returned reference"
    let storage := (← get).storage
    let choices ← (List.range c.width).mapM fun i => do
      let moved ← relocate storage refs src dst (some i)
      return ((i : Int), ⟨⟨pc, moved, storage⟩, [.transfer src dst (some i)]⟩)
    return .call slot xs ⟨writes, .select choices⟩
  | .value dst =>
    if abi.returnsRef then throw "lost returned reference"
    let w := abi.resultWidth
    let base ← locate b refs .write dst w
    unless (b.slots.drop base).take w == abi.outputs.take w do throw "incompatible return type"
    let writes := if w == 0 then writes else writes ++ [⟨0, base, w⟩]
    return .call slot xs ⟨writes, .direct (← nextEdge pc refs)⟩

/-- Only the result and the final owner cells cross the ABI. A returned
reference is encoded by the field selected in its unique owner. -/
def finish (b : Body) (refs : Refs) : Decode Action := do
  let sig := b.cfg.layout
  let mut result := (List.range sig.resultWidth).map fun i => Scalar.slot (sig.inputs.length + i)
  if sig.returnsRef then
    let [r] := sig.roots | throw "ambiguous returned loan"
    let some view := refs.find? (·.holder == 0) | throw "missing returned reference"
    unless view.width == 1 && r.base ≤ view.base && view.base < r.base + r.width do
      throw "returned loan escapes its owner"
    let base ← locate b refs .lend ⟨some 0, 0⟩ 1
    result := [.num (base - r.base : Nat)]
  else
    let _ ← locate b refs .read ⟨none, sig.inputs.length⟩ sig.resultWidth
  for r in sig.roots do (← get).storage.check r.base r.width true
  return .ret (result ++ sig.tail.map Scalar.slot) sig.outputs

end Svr.Semantics
