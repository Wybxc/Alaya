import Svr.Semantics.Radium.Typed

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
def Allocation.liveLimit (a : Allocation) := if a.contents.isSome then a.limit.toNat else 0
def Allocation.contains (a : Allocation) (addr : Int) (n : Nat) : Bool :=
  a.base ≤ addr && addr + (n : Int) ≤ a.limit

def Allocation.disjoint (a : Allocation) (addr : Int) (n : Nat) : Bool :=
  a.contents.isNone || a.size == 0 || n == 0 || a.limit ≤ addr || addr + (n : Int) ≤ a.base

/-- The contiguous allocation identifiers reserved at function entry.
The endpoint is fixed even if another thread enters a frame later. -/
structure StackSpan where
  first : Nat
  count : Nat
  deriving DecidableEq, Repr

def StackSpan.contains (s : StackSpan) (i : Nat) : Bool :=
  s.first ≤ i && i < s.first + s.count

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

/-- Live allocations determine the address space occupied by a call.
Retired identities stay in the history and consume no address space. -/
def active (h : Heap) (id : Nat) : Option (Int × Nat × Kind) :=
  h.blocks[id]?.bind fun b => if b.contents.isSome then some (b.base,b.size,b.kind) else none

def high (h : Heap) : Nat := h.blocks.foldl (fun n a => max n a.liveLimit) 1

def LayoutCost (l : Layout) := l.size + l.align

def address (h : Heap) (l : Layout) := ((h.high + l.align - 1) / l.align) * l.align

/-- A deterministic choice above all live allocations. Consecutive calls
can reuse stack addresses with distinct provenance. -/
def allocate (h : Heap) (kind : Kind) (l : Layout) (v : Value) : Option (Loc × Heap) :=
  h.allocateAt kind (h.address l) l v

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
def access {α : Type} (h : Heap) (p : Loc) (l : Layout)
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

/-- The address is decoded independently of the value being loaded or stored. -/
def perform (h : Heap) (a : MemoryAccess) : Option (AccessResult × Heap) := do
  let p ← decodeRawPtr a.address
  h.access p a.type.layout a.apply

/-- An integer address, a function pointer or damaged pointer fragments
cannot grant access to a nonempty region. Zero-byte operations have a
separate rule for provenance-free addresses. -/
theorem perform_provenance {h h' : Heap} {a : MemoryAccess} {result}
    (positive : a.type.layout.size ≠ 0) (ok : h.perform a = some (result,h')) :
    ∃ p id, decodePtr a.address = some p ∧ p.provenance = .alloc id := by
  obtain ⟨p, raw, accessOk⟩ := Option.bind_eq_some_iff.mp ok
  have allocated : ∃ id, p.provenance = .alloc id := by
    cases tag : p.provenance with
    | alloc id => exact ⟨id, rfl⟩
    | none | function =>
      simp [access, inBounds, tag, positive, guard] at accessOk <;> contradiction
  obtain ⟨id, tag⟩ := allocated
  cases decoded : decodePtr a.address with
  | none => simp [detached decoded raw] at tag
  | some q =>
    simp [decodeRawPtr, decoded] at raw
    exact ⟨q, id, rfl, raw.symm ▸ tag⟩

/-- Close only this frame's stack allocations. Frames can return in
either order when two threads use the same physical heap. -/
def close (h : Heap) (span : StackSpan) : Heap :=
  ⟨h.blocks.mapIdx fun i a =>
    if span.contains i && a.kind == .stack then {a with contents := none} else a⟩

@[simp] theorem close_length (h : Heap) (span : StackSpan) :
    (h.close span).blocks.length = h.blocks.length := by simp [close]

theorem close_outside {h : Heap} {i : Nat} {span : StackSpan} (outside : span.contains i = false) :
    (h.close span).blocks[i]? = h.blocks[i]? := by
  simp [close, List.getElem?_mapIdx, outside]

theorem close_old {h : Heap} {i : Nat} {span : StackSpan} (prior : i < span.first) :
    (h.close span).blocks[i]? = h.blocks[i]? :=
  close_outside (by simp [StackSpan.contains,Nat.not_le.mpr prior])

theorem close_later {h : Heap} {i : Nat} {span : StackSpan} (later : span.first + span.count ≤ i) :
    (h.close span).blocks[i]? = h.blocks[i]? :=
  close_outside (by simp [StackSpan.contains,Nat.not_lt.mpr later])

theorem active_close (h : Heap) (span : StackSpan) (i : Nat) :
    (h.close span).active i =
      (h.active i).filter (fun x => !(span.contains i && x.2.2 == .stack)) := by
  simp only [active,close,List.getElem?_mapIdx]
  cases h.blocks[i]? with
  | none => rfl
  | some a =>
    simp only [Option.map_some,Option.bind_some]
    cases inside : span.contains i <;> by_cases k : a.kind = .stack <;>
      cases live : a.contents.isSome <;> simp [Option.filter,k,live]

theorem close_congr {t h : Heap} (same : t.active = h.active) (span : StackSpan) :
    (t.close span).active = (h.close span).active := by
  funext i
  rw [active_close,active_close,same]

@[simp] theorem close_empty (h : Heap) (first : Nat) :
    h.close ⟨first,0⟩ = h := by
  apply congrArg Heap.mk
  apply List.ext_getElem?
  intro i
  apply close_outside
  simp [StackSpan.contains]

theorem close_commute (h : Heap) (a b : StackSpan) :
    (h.close a).close b = (h.close b).close a := by
  apply congrArg Heap.mk
  apply List.ext_getElem?
  intro i
  simp only [close,List.getElem?_mapIdx]
  cases h.blocks[i]? with
  | none => rfl
  | some block =>
    cases a.contains i <;> cases b.contains i <;> by_cases k : block.kind = .stack <;>
      simp [k]

/-- Reserve a frame one allocation at a time. -/
theorem close_cons (h : Heap) (first count : Nat) :
    ((h.close ⟨first+1,count⟩).close ⟨first,1⟩).active =
      (h.close ⟨first,count+1⟩).active := by
  funext i
  rw [active_close,active_close,active_close]
  by_cases early : i < first
  · simp [StackSpan.contains,Nat.not_le.mpr early,show ¬first+1 ≤ i by omega]
  by_cases atFirst : i = first
  · subst i
    simp [StackSpan.contains,show ¬first+1 ≤ first by omega]
  simp [StackSpan.contains,show first ≤ i by omega,show first+1 ≤ i by omega,
    show ¬i < first+1 by omega,show first+1+count = first+(count+1) by omega]

/-- Retired allocations stay in the history, including when their old
addresses are reused. All pointers into the dead block become unusable. -/
def Retired (h : Heap) (p : Loc) : Prop :=
  ∃ id a, p.provenance = .alloc id ∧ h.blocks[id]? = some a ∧ a.contents = none

theorem close_retired {h : Heap} {span : StackSpan} {i : Nat} {b : Allocation} {addr : Int}
    (new : span.contains i = true) (found : h.blocks[i]? = some b) (owned : b.kind = .stack) :
    (h.close span).Retired ⟨.alloc i,addr⟩ := by
  exact ⟨i,{b with contents := none},rfl,by simp [close,List.getElem?_mapIdx,found,new,owned],rfl⟩

private theorem free_block {h h' : Heap} {k p l} (freed : h.free k p l = some h') :
    ∃ id a v, p.provenance = .alloc id ∧ h.blocks[id]? = some a ∧ a.contents = some v ∧
      h' = ⟨h.blocks.set id {a with contents := none}⟩ := by
  unfold free at freed
  cases tag : p.provenance <;> simp [tag] at freed
  case alloc id =>
    cases get : h.blocks[id]? <;> simp [get] at freed
    case some a =>
      cases data : a.contents <;> simp [data] at freed
      case some v =>
        simp [guard] at freed
        repeat' first | contradiction | split at freed
        cases freed
        exact ⟨id, a, v, rfl, get, data, rfl⟩

theorem free_retired {h h' : Heap} {k p l} (freed : h.free k p l = some h') : h'.Retired p := by
  obtain ⟨id, a, _, tag, get, _, rfl⟩ := free_block freed
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp get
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

/-- Retirement applies to the entire provenance, including derived pointers. -/
theorem Retired.alias {h : Heap} {p q : Loc} (dead : h.Retired p)
    (same : q.provenance = p.provenance) : h.Retired q := by
  obtain ⟨id, a, tag, get, absent⟩ := dead
  exact ⟨id, a, same.trans tag, get, absent⟩

private theorem Retired.replaceLive {h : Heap} {p : Loc} {j : Nat} {b : Allocation} {v : Chunk}
    (dead : h.Retired p) (found : h.blocks[j]? = some b) (live : b.contents = some v)
    (next : Option Chunk) : Retired ⟨h.blocks.set j {b with contents := next}⟩ p := by
  obtain ⟨i, a, tag, get, absent⟩ := dead
  have ne : j ≠ i := by
    intro eq
    subst j
    rw [get] at found
    cases found
    simp [absent] at live
  exact ⟨i, a, tag, by simpa only [List.getElem?_set_ne ne] using get, absent⟩

theorem Retired.free {h h' : Heap} {p q : Loc} {k l} (dead : h.Retired p)
    (freed : h.free k q l = some h') : h'.Retired p := by
  obtain ⟨_, _, _, _, get, data, rfl⟩ := free_block freed
  exact dead.replaceLive get data none

private theorem Retired.afterAccess {α : Type} {h h' : Heap} {p q : Loc} {l : Layout}
    {f : Chunk → Nat → Option (α × Chunk)} {result : α} (dead : h.Retired p)
    (ok : h.access q l f = some (result,h')) : h'.Retired p := by
  unfold access at ok
  simp [guard] at ok
  split at ok <;> try contradiction
  cases tag : q.provenance <;> simp [tag] at ok
  case none =>
    cases get : f [] 0 <;> simp [get] at ok
    exact ok.2 ▸ dead
  case alloc id =>
    cases get : h.blocks[id]? <;> simp [get] at ok
    case some a =>
      cases data : a.contents <;> simp [data] at ok
      case some v =>
        cases out : f v (q.addr - a.base).toNat <;> simp [out] at ok
        case some pair =>
          rw [← ok.2]
          exact dead.replaceLive get data (some pair.2)

theorem Retired.read {h h' : Heap} {p q : Loc} {l o v} (dead : h.Retired p)
    (ok : h.read q l o = some (v,h')) : h'.Retired p :=
  dead.afterAccess ok

theorem Retired.write {h h' : Heap} {p q : Loc} {l o v} (dead : h.Retired p)
    (ok : h.write q l o v = some h') : h'.Retired p := by
  unfold Heap.write at ok
  simp [guard] at ok
  split at ok <;> try contradiction
  cases got : h.access q l (fun c i => (store c o i v).bind fun next => some ((), next)) <;>
    simp [got] at ok
  case some pair =>
    rw [← ok]
    exact dead.afterAccess got

theorem Retired.perform {h h' : Heap} {p : Loc} {a result} (dead : h.Retired p)
    (ok : h.perform a = some (result,h')) : h'.Retired p := by
  obtain ⟨q, _, operation⟩ := Option.bind_eq_some_iff.mp ok
  exact dead.afterAccess operation

private theorem Retired.noAccess {h : Heap} {p : Loc} (dead : h.Retired p) (l : Layout)
    {α : Type} (f : Chunk → Nat → Option (α × Chunk)) : h.access p l f = none := by
  obtain ⟨id,a,tag,get,absent⟩ := dead
  simp [access, tag, get, absent]

theorem Retired.noRead {h : Heap} {p : Loc} (dead : h.Retired p) (l : Layout) (o : Order) :
    h.read p l o = none := dead.noAccess l _

theorem Retired.noWrite {h : Heap} {p : Loc} (dead : h.Retired p)
    (l : Layout) (o : Order) (v : Value) : h.write p l o v = none := by
  simp [Heap.write, dead.noAccess]

theorem Retired.noPerform {h : Heap} {p : Loc} (dead : h.Retired p)
    (a : MemoryAccess) (address : decodePtr a.address = some p) : h.perform a = none := by
  simp [Heap.perform, decodeRawPtr, address, dead.noAccess]

end Heap
end Svr.Semantics.Radium
