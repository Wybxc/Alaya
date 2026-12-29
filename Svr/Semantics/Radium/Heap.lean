import Svr.Semantics.Radium.Memory

/-! A finite allocation history. An allocation identity is the index of its
record. Each live record owns disjoint consecutive byte cells. Retiring a
record drops its cells and keeps its extent, which distinguishes a stale
pointer from a fresh allocation at the same numerical address. -/
namespace Svr.Semantics.Radium

inductive Kind where
  | stack | heap | global
  deriving DecidableEq, Repr

structure Allocation where
  base : Int
  size : Nat
  kind : Kind
  contents : Option Chunk
  deriving DecidableEq, Repr

def Allocation.limit (a : Allocation) := a.base + a.size
def Allocation.contains (a : Allocation) (addr : Int) (n : Nat) : Bool :=
  a.base ≤ addr && addr + (n : Int) ≤ a.limit

def Allocation.disjoint (a : Allocation) (addr : Int) (n : Nat) : Bool :=
  a.contents.isNone || a.size == 0 || n == 0 || a.limit ≤ addr || addr + (n : Int) ≤ a.base

structure Heap where
  blocks : List Allocation := []
  deriving DecidableEq, Repr

namespace Heap

def empty : Heap := {}

/-- Bounds do not imply liveness. One-past addresses are in bounds for
zero bytes. A provenance-free pointer is useful only for zero-sized access. -/
def inBounds (h : Heap) (p : Loc) (n : Nat) : Bool :=
  match p.provenance with
  | .alloc id => h.blocks[id]?.any (·.contains p.addr n)
  | .none => n == 0 && 0 < p.addr && IntType.usize.contains p.addr
  | .function => false

def alive (h : Heap) (p : Loc) : Bool :=
  match p.provenance with
  | .alloc id => h.blocks[id]?.any (·.contents.isSome)
  | .none => 0 < p.addr && IntType.usize.contains p.addr
  | .function => false

def valid (h : Heap) (p : Loc) := h.alive p && h.inBounds p 0

def offset (h : Heap) (p : Loc) (l : Layout) (n : Int) : Option Loc := do
  let q := p.offset l n
  guard (h.inBounds p 0 && h.inBounds q 0 && IntType.isize.contains (n * l.size))
  return q

/-- Separate the choice of address from the permission to allocate there.
Address zero and the top byte are reserved. -/
def allocateAt (h : Heap) (kind : Kind) (base : Int) (l : Layout) (v : Value) :
    Option (Loc × Heap) := do
  let p : Loc := ⟨.alloc h.blocks.length, base⟩
  guard (l.wellFormed && p.aligned l && v.length == l.size)
  guard (0 < base && base + (l.size : Int) < IntType.usize.max)
  guard (kind != .heap || l.size != 0)
  guard (h.blocks.all (·.disjoint base l.size))
  return (p, ⟨h.blocks ++ [⟨base,l.size,kind,some (bytes v)⟩]⟩)

/-- A deterministic choice for the executable interpreter. The primitive
above also permits reusing a freed address with a fresh identity. -/
def allocate (h : Heap) (kind : Kind) (l : Layout) (v : Value) : Option (Loc × Heap) :=
  let first := h.blocks.foldl (fun n a => max n a.limit.toNat) 1
  let base := ((first + l.align - 1) / l.align) * l.align
  h.allocateAt kind base l v

def reserve (h : Heap) (kind : Kind) (l : Layout) :=
  h.allocate kind l (List.replicate l.size .poison)

def free (h : Heap) (kind : Kind) (p : Loc) (l : Layout) : Option Heap := do
  let .alloc id := p.provenance | none
  let a ← h.blocks[id]?
  let data ← a.contents
  guard (p.aligned l && p.addr == a.base && l.size == a.size && kind == a.kind)
  guard (kind != .global && (kind != .heap || l.size != 0))
  guard (data.all (Cell.writable .sc))
  return ⟨h.blocks.set id {a with contents := none}⟩

/-- Reads and writes use the same alignment, bounds and provenance check.
The continuation receives a byte offset within exactly one live block. -/
private def access {α : Type} (h : Heap) (p : Loc) (l : Layout)
    (f : Chunk → Nat → Option (α × Chunk)) : Option (α × Heap) := do
  guard (p.aligned l && h.inBounds p l.size)
  match p.provenance with
  | .function => none
  | .none =>
    let (v, _) ← f [] 0
    return (v,h)
  | .alloc id =>
    let a ← h.blocks[id]?
    let data ← a.contents
    let (v, next) ← f data (p.addr - a.base).toNat
    return (v, ⟨h.blocks.set id {a with contents := some next}⟩)

def read (h : Heap) (p : Loc) (l : Layout) (o : Order) : Option (Value × Heap) :=
  h.access p l fun c i => load c o i l.size

def write (h : Heap) (p : Loc) (l : Layout) (o : Order) (v : Value) : Option Heap := do
  guard (v.length == l.size)
  let (_, h') ← h.access p l fun c i => do return ((), ← store c o i v)
  return h'

/-- Retired allocations stay in the history, including when their old
addresses are reused. All pointers into the dead block become unusable. -/
def Retired (h : Heap) (p : Loc) : Prop :=
  ∃ id a, p.provenance = .alloc id ∧ h.blocks[id]? = some a ∧ a.contents = none

theorem free_retired {h h' : Heap} {k p l} (freed : h.free k p l = some h') : h'.Retired p := by
  unfold free at freed
  cases tag : p.provenance <;> simp [tag] at freed
  case alloc id =>
    cases get : h.blocks[id]? <;> simp [get] at freed
    case some a =>
      cases data : a.contents <;> simp [data] at freed
      case some v =>
        obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp get
        simp [guard] at freed
        repeat' first | contradiction | split at freed
        cases freed
        exact ⟨id, {a with contents := none}, tag, by simp [bound], rfl⟩

theorem Retired.allocateAt {h h' : Heap} {p q k addr l v} (dead : h.Retired p)
    (fresh : h.allocateAt k addr l v = some (q,h')) : h'.Retired p := by
  obtain ⟨id,a,tag,get,absent⟩ := dead
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp get
  unfold Heap.allocateAt at fresh
  simp [guard] at fresh
  repeat' first | contradiction | split at fresh
  cases fresh
  exact ⟨id, a, tag, by simpa only [List.getElem?_append_left bound] using get, absent⟩

private theorem Retired.noAccess {h : Heap} {p : Loc} (dead : h.Retired p) (l : Layout)
    {α : Type} (f : Chunk → Nat → Option (α × Chunk)) : h.access p l f = none := by
  obtain ⟨id,a,tag,get,absent⟩ := dead
  simp [access, tag, get, absent]

theorem Retired.noRead {h : Heap} {p : Loc} (dead : h.Retired p) (l : Layout) (o : Order) :
    h.read p l o = none := dead.noAccess l _

theorem Retired.noWrite {h : Heap} {p : Loc} (dead : h.Retired p)
    (l : Layout) (o : Order) (v : Value) : h.write p l o v = none := by
  simp [write, dead.noAccess]

end Heap
end Svr.Semantics.Radium
