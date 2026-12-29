import Svr.Semantics.Radium.Memory

/-! Scalar operand validity. Integer loads require plain bytes. A raw
pointer load can also reconstruct an address, but only an intact pointer
retains provenance. RefinedRust's validity.v additionally excludes null
for a reference. These checks are independent of borrow permissions. -/
namespace Svr.Semantics.Radium

private def Byte.detach : Byte → Option Byte
  | .plain b => some (.plain b)
  | .poison => none
  | .fragment p i => do
    guard (i < IntType.usize.width.bytes && IntType.usize.contains p.addr)
    return .plain (Fin.ofNat 256 (p.addr.toNat / 256 ^ i))

def decodeRawPtr (v : Value) : Option Loc := do
  if let some p := decodePtr v then return p
  let addr ← decodeInt .usize (← v.mapM Byte.detach)
  return ⟨.none,addr⟩

def decodeRef (v : Value) : Option Loc := do
  let p ← decodeRawPtr v
  guard (p.addr ≠ 0)
  return p

theorem detached {v : Value} {p : Loc} (invalid : decodePtr v = none)
    (ok : decodeRawPtr v = some p) : p.provenance = .none := by
  simp [decodeRawPtr, invalid] at ok
  cases bs : v.mapM Byte.detach <;> simp [bs] at ok
  case some bytes =>
    cases d : decodeInt .usize bytes <;> simp [d] at ok
    cases ok
    rfl

theorem nonnull {v : Value} {p : Loc} (ok : decodeRef v = some p) : p.addr ≠ 0 := by
  cases raw : decodeRawPtr v <;> simp [decodeRef, raw, guard] at ok
  split at ok
  · contradiction
  · cases ok
    assumption

inductive OpType where
  | int (ty : IntType)
  | bool
  | ptr
  | ref
  | fnPtr
  | untyped (layout : Layout)
  deriving DecidableEq, Repr

namespace OpType

def layout : OpType → Layout
  | .int ty => ty.layout
  | .bool => Width.w8.layout
  | .ptr | .ref | .fnPtr => IntType.usize.layout
  | .untyped l => l

def Denote : OpType → Type
  | .int _ => Int
  | .bool => Bool
  | .ptr | .ref | .fnPtr => Loc
  | .untyped _ => Value

def decode : (t : OpType) → Value → Option t.Denote
  | .int ty, v => decodeInt ty v
  | .bool, v => decodeBool v
  | .ptr, v => decodeRawPtr v
  | .ref, v => decodeRef v
  | .fnPtr, v => decodePtr v
  | .untyped l, v => if v.length == l.size then some v else none

def encode : (t : OpType) → t.Denote → Option Value
  | .int ty, z => encodeInt ty z
  | .bool, b => some (encodeBool b)
  | .ptr, p => encodePtr p
  | .ref, p => if p.addr == 0 then none else encodePtr p
  | .fnPtr, p => encodePtr p
  | .untyped l, v => if v.length == l.size then some v else none

theorem roundtrip {t : OpType} {x : t.Denote} {v : Value} (ok : t.encode x = some v) :
    t.decode v = some x := by
  cases t with
  | int ty => exact (int_roundtrip ok).2
  | bool => simp [encode] at ok; subst v; exact bool_roundtrip _
  | ptr =>
    change encodePtr x = some v at ok
    change decodeRawPtr v = some _
    simp [decodeRawPtr, pointer_roundtrip ok]
  | fnPtr => exact pointer_roundtrip ok
  | ref =>
    simp only [encode] at ok
    split at ok
    · contradiction
    next ne =>
      have nonzero : (x : Loc).addr ≠ 0 := by simpa using ne
      change decodeRef v = some _
      have raw : decodeRawPtr v = some (x : Loc) := by
        simp [decodeRawPtr, pointer_roundtrip ok]
        rfl
      simp [decodeRef, raw, guard, nonzero, Option.bind]
  | untyped l =>
    simp only [encode] at ok
    split at ok
    · cases ok
      simp [decode, *]
    · contradiction

/-- One physical read followed by validation at the requested type. -/
def load (t : OpType) (c : Chunk) (o : Order) (offset : Nat) : Option (t.Denote × Chunk) := do
  let (v,next) ← Radium.load c o offset t.layout.size
  return (← t.decode v,next)

def store (t : OpType) (c : Chunk) (o : Order) (offset : Nat) (x : t.Denote) : Option Chunk := do
  Radium.store c o offset (← t.encode x)

theorem load_at (t : OpType) (pre post : Chunk) (x : t.Denote) {v : Value}
    (ok : t.encode x = some v) (width : v.length = t.layout.size) :
    t.load (pre ++ bytes v ++ post) .sc pre.length = some (x, pre ++ bytes v ++ post) := by
  rw [load, ← width, Radium.load_at]
  simp [roundtrip ok]

theorem store_at (t : OpType) (pre post : Chunk) (old : Value) (x : t.Denote) {v : Value}
    (ok : t.encode x = some v) (width : v.length = old.length) :
    t.store (pre ++ bytes old ++ post) .sc pre.length x =
      some (pre ++ bytes v ++ post) := by
  rw [store, ok]
  exact Radium.store_at pre post old v width

end OpType

inductive Operation where
  | deref
  | assign (v : Value)
  deriving Repr, DecidableEq

structure MemoryAccess where
  address : Value
  type : OpType
  op : Operation
  order : Order := .sc
  deriving Repr, DecidableEq

inductive AccessResult where
  | done (v : Value)
  | resume (next : MemoryAccess)
  deriving Repr, DecidableEq

/-- Typed DerefS and AssignS. The first phase checks the operand and
locks the bytes. Only the second phase exposes the result or commits
the write. Its continuation carries the original operand and address. -/
def MemoryAccess.apply (a : MemoryAccess) (data : Chunk) (offset : Nat) :
    Option (AccessResult × Chunk) := do
  let (result,next) ← match a.op with
    | .deref => do
      let (x,next) ← a.type.load data a.order offset
      pure (← a.type.encode x, next)
    | .assign v => do
      guard a.type.layout.wellFormed
      let x ← a.type.decode v
      pure ([], ← a.type.store data a.order offset x)
  if a.order == .first then return (.resume {a with order := .second},next)
  return (.done result,next)

end Svr.Semantics.Radium
