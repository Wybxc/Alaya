import Svr.Semantics.Radium.Value

/-! Small memory operations corresponding to Radium heap.v and the
DerefS and AssignS rules. A non-atomic access takes two steps, so an
interleaved conflicting access can get stuck in the intermediate state. -/
namespace Svr.Semantics.Radium

inductive Order where
  | sc | first | second
  deriving DecidableEq, Repr

inductive Lock where
  | readers (count : Nat)
  | writer
  deriving DecidableEq, Repr

structure Cell where
  byte : Byte
  lock : Lock := .readers 0
  deriving DecidableEq, Repr

abbrev Chunk := List Cell

def bytes (v : Value) : Chunk := v.map (fun b => ⟨b,.readers 0⟩)

def window (c : Chunk) (offset size : Nat) := (c.drop offset).take size

def replace (c : Chunk) (offset : Nat) (v : Chunk) :=
  c.take offset ++ v ++ c.drop (offset + v.length)

def Cell.read (o : Order) (c : Cell) : Option Cell :=
  match o, c.lock with
  | .sc, .readers _ => some c
  | .first, .readers n => some {c with lock := .readers (n+1)}
  | .second, .readers (n+1) => some {c with lock := .readers n}
  | _, _ => none

def Cell.writable (o : Order) (c : Cell) : Bool :=
  c.lock == if o == .second then .writer else .readers 0

def load (c : Chunk) (o : Order) (offset size : Nat) : Option (Value × Chunk) := do
  guard (offset + size ≤ c.length)
  let cells := window c offset size
  let next ← cells.mapM (Cell.read o)
  return (cells.map Cell.byte, replace c offset next)

def store (c : Chunk) (o : Order) (offset : Nat) (v : Value) : Option Chunk := do
  guard (offset + v.length ≤ c.length)
  let cells := window c offset v.length
  guard (cells.all (Cell.writable o))
  let next := if o == .first then cells.map (fun b => {b with lock := .writer}) else bytes v
  return replace c offset next

@[simp] theorem bytes_length (v : Value) : (bytes v).length = v.length := by simp [bytes]
@[simp] theorem bytes_append (a b : Value) : bytes (a ++ b) = bytes a ++ bytes b := by simp [bytes]

@[simp] theorem window_at (pre v post : Chunk) :
    window (pre ++ v ++ post) pre.length v.length = v := by simp [window, List.append_assoc]

theorem replace_at (pre v post next : Chunk) (size : next.length = v.length) :
    replace (pre ++ v ++ post) pre.length next = pre ++ next ++ post := by
  simp [replace, size, List.append_assoc, ← List.drop_drop]

private theorem read_bytes (v : Value) : (bytes v).mapM (Cell.read .sc) = some (bytes v) := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    change (Cell.mk b (.readers 0) :: bytes v).mapM (Cell.read .sc) = _
    rw [List.mapM_cons, ih]
    rfl

theorem load_at (pre post : Chunk) (v : Value) :
    load (pre ++ bytes v ++ post) .sc pre.length v.length =
      some (v, pre ++ bytes v ++ post) := by
  have w : window (pre ++ bytes v ++ post) pre.length v.length = bytes v := by
    simpa using window_at pre (bytes v) post
  have r := replace_at pre (bytes v) post (bytes v) rfl
  have atByte : (bytes v).map Cell.byte = v := by simp [bytes, Function.comp_def]
  simp only [load, w, read_bytes, atByte]
  simp [guard]
  simpa only [List.append_assoc] using r

theorem store_at (pre post : Chunk) (v next : Value) (size : next.length = v.length) :
    store (pre ++ bytes v ++ post) .sc pre.length next =
      some (pre ++ bytes next ++ post) := by
  have w : window (pre ++ bytes v ++ post) pre.length v.length = bytes v := by
    simpa using window_at pre (bytes v) post
  have r := replace_at pre (bytes v) post (bytes next) (by simpa)
  have allowed : (bytes v).all (Cell.writable .sc) := by simp [bytes, Cell.writable]
  simp only [store, size, w, allowed]
  simp [guard]
  simpa only [List.append_assoc] using r

end Svr.Semantics.Radium
