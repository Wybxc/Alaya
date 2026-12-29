import Svr.Semantics
import Svr.Link.Resolve

/-! Compare native Rust offsets and observations with the physical heap
throughout the call, including the instant before caller resumption. -/
open Svr.Semantics

private structure Sample where
  label : String
  args : List Int
  result : List Int
  inputBytes : List Int
  outputBytes : List Int
  before : List Int
  after : List Int
  lent : List Nat
  deriving Lean.FromJson

private def bytes (xs : List Int) : IO Radium.Value := xs.mapM fun n => do
  if n == -1 then return .poison
  if h : 0 ≤ n ∧ n.toNat < 256 then return .plain ⟨n.toNat,h.2⟩
  throw (IO.userError s!"invalid reference byte {n}")

private def checkPacket (h : Radium.Heap) (expected : List Int) : IO Radium.Loc := do
  let some b := h.blocks.head? | throw (IO.userError "no packet allocation")
  let some cs := b.contents | throw (IO.userError "packet retired early")
  unless cs.map Radium.Cell.byte == (← bytes expected) do
    throw (IO.userError s!"native bytes or padding differ at {b.base}")
  return ⟨.alloc 0,b.base⟩

private def checkPointers (m : Machine) (fields : List Radium.Loc) : IO Unit := do
  let .running i c f regs k := m.config | throw (IO.userError "expected running frame")
  let some ptrs := regs.mapM fun r => Radium.decodePtr r.2
    | throw (IO.userError "undecodable pointer fragments")
  unless ptrs.length == fields.length && fields.all ptrs.contains do
    throw (IO.userError s!"lost provenance or offset {repr ptrs} vs {repr fields}")
  let (id,_) :: rest := regs | throw (IO.userError "missing pointer register")
  let p :: _ := ptrs | throw (IO.userError "empty pointers")
  -- A different provenance at the correct numerical address cannot authorize a step.
  let forged := (id,Radium.pointerBytes {p with provenance := .alloc m.heap.blocks.length}) :: rest
  if (step ⟨.running i c f forged k,m.heap⟩).isSome then
    throw (IO.userError "forged register accepted")

private def inspect (image : Image) (s : Sample) : IO Unit := do
  let v := ofFields s.args
  unless image.run 512 v == .returned (ofFields s.result) do
    throw (IO.userError s!"{s.label} value mismatch on {s.args}")
  unless image.runBytes 512 (← bytes s.inputBytes) == .returned (← bytes s.outputBytes) do
    throw (IO.userError s!"{s.label} normalized byte ABI mismatch")
  let some initial := image.launch v | throw (IO.userError "cannot enter")
  let packet ← checkPacket initial.heap s.before
  if !s.after.isEmpty then checkPointers initial [packet]
  let mut m := initial
  let mut called := false
  let mut resumed := false
  for _ in [:512] do
    match m.config with
    | .running _ _ f _ (_ :: _) =>
      if !called then
        let lent := s.lent.map fun (n : Nat) => packet.shift n
        checkPointers m lent
        unless (f.fields.take lent.length).map Field.loc == lent do
          throw (IO.userError "callee did not receive the original fields in argument order")
        unless f.first == initial.heap.blocks.length do
          throw (IO.userError "callee did not follow caller allocations")
        called := true
    | .returning _ (_ :: _) =>
      -- The caller has not run its delivery instruction yet.
      discard <| checkPacket m.heap s.after
      let n := initial.heap.blocks.length
      unless n < m.heap.blocks.length && (m.heap.blocks.drop n).all (·.contents.isNone) &&
          (m.heap.blocks.take n).all (·.contents.isSome) do
        throw (IO.userError "incorrect frame retirement")
      resumed := true
    | .returning _ [] =>
      unless called == !s.lent.isEmpty && resumed == called do
        throw (IO.userError "missed call boundary")
      if !s.after.isEmpty then discard <| checkPacket m.heap s.after
      unless (m.heap.blocks.drop (if s.after.isEmpty then 0 else 1)).all (·.contents.isNone) do
        throw (IO.userError "private object escaped")
      return
    | _ => pure ()
    let some (_,next) := step m | throw (IO.userError s!"{s.label} stuck")
    m := next
  throw (IO.userError s!"{s.label} did not finish")

def main (args : List String) : IO Unit := do
  let [program,samples] := args | throw (IO.userError "expected a program and Rust observations")
  let data ← IO.ofExcept (Svr.Protocol.Input.decode (← IO.FS.readFile program))
  let images ← IO.ofExcept (Svr.Link.images data)
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile samples))
  let rows : List Sample ← IO.ofExcept (Lean.fromJson? json)
  for s in rows do
    let some (_,image) := images.find? (·.1 == s.label)
      | throw (IO.userError s!"missing {s.label}")
    inspect image s
  IO.println s!"Checked {rows.length} native Rust results, packed ABIs, heap bytes and call frames"
