import Svr.Rust
import Svr.Semantics.Frame

/-! Map MIR locals to their objects. The order used to enumerate fields is
independent of physical offsets. Borrowed parameters come first so the
suspended caller can lend just those locations. -/
namespace Svr.Rust

namespace Signature

def owners (l : Signature) := (l.parameters.filter RustType.reference).map RustType.target
def arguments (l : Signature) := l.parameters.filter (!·.reference)
def ownedTypes (l : Signature) := Svr.Semantics.objectTypes l.owners
def valueTypes (l : Signature) := Svr.Semantics.objectTypes l.arguments
def byValue (l : Signature) := (List.range l.inputs.length).filter fun i => !l.tail.contains i
def order (l : Signature) := l.tail ++ l.byValue

/-- An argument's starting field in the active frame. -/
def parameterBase (l : Signature) (i : Nat) : Nat :=
  let before := l.parameters.take i
  if l.parameters[i]?.any RustType.reference then
    (before.filter RustType.reference).foldl (fun n t => n + t.target.scalars.length) 0
  else
    l.ownedTypes.length + (Svr.Semantics.objectTypes (before.filter (!·.reference))).length

def bindings (l : Signature) : List Root :=
  l.roots.map fun r => {r with base := l.parameterBase (r.holder-1)}

end Signature

namespace CFG

/-- Pointers in this fragment are non-addressable registers. Objects
whose address can be taken have disjoint native stack allocations. -/
def privateObjects (b : CFG) :=
  (b.signature.result :: b.locals).filter (·.pointee?.isNone)

def objects (b : CFG) := b.signature.arguments ++ b.privateObjects
def fieldTypes (b : CFG) := b.signature.ownedTypes ++ Svr.Semantics.objectTypes b.objects

def base (b : CFG) (id : Nat) : Nat :=
  let s := b.signature
  if id != 0 && id ≤ s.parameters.length then s.parameterBase (id - 1) else
    let before := if id == 0 then [] else s.result :: b.locals.take (id-1-s.parameters.length)
    s.ownedTypes.length + s.valueTypes.length + (before.flatMap RustType.scalars).length

end CFG
end Svr.Rust

namespace Svr.Semantics
open Svr.Rust

/-- A destructor that has taken responsibility for the whole object.
Its fields must be destroyed in declaration order. An empty list means
that the borrowed owner must be replaced before ordinary code resumes. -/
structure PendingDrop where
  owner : Place
  remaining : List Place
  deriving DecidableEq, Lean.ToExpr, Repr

structure Storage where
  vacant : List Nat
  initialized : List Nat
  pending : Option PendingDrop := none
  deriving DecidableEq, Lean.ToExpr, Repr

def validateStorage (cfg : CFG) : Except String Unit := do
  for id in cfg.managed do
    unless cfg.signature.parameters.length < id && id < cfg.declarations.length do
      throw "storage marker outside the local frame"

private def retire (id : Nat) : List Nat → List Nat
  | [] => [id]
  | x :: xs =>
    if id < x then id :: x :: xs else
    if id == x then x :: xs else x :: retire id xs

private theorem mem_retire (id : Nat) (xs : List Nat) : id ∈ retire id xs := by
  induction xs with
  | nil => simp [retire]
  | cons x xs ih =>
    simp only [retire]
    split
    · exact .head _
    · split
      · simp_all
      · exact .tail _ ih

/-- Vacancy and initialization are sets. Both use ascending order, so
reactivating and retiring temporaries recovers the same control state
regardless of the order of their storage markers. -/
def Storage.entry (cfg : CFG) : Storage :=
  ⟨cfg.managed.foldr retire [], List.range (cfg.signature.ownedTypes.length + cfg.signature.valueTypes.length), none⟩

/-- A move invalidates exactly the scalar leaves of its projection.
The object's allocation and all disjoint fields remain live. -/
def Storage.taken (m : Storage) (base width : Nat) : Storage :=
  {m with initialized := m.initialized.filter fun i => i < base || base + width ≤ i}

def Storage.change (m : Storage) (id base width : Nat) (live : Bool) : Storage :=
  let vacant := if live then m.vacant.erase id
    else retire id m.vacant
  {(m.taken base width) with vacant}

def Storage.require (m : Storage) (h : Nat) (pointer : Bool) : Except String Unit := do
  if m.vacant.contains h then
    if pointer then throw s!"unallocated pointer _{h}" else throw s!"unallocated local _{h}"

def Storage.check (m : Storage) (base width : Nat) : Except String Unit := do
  if let some i := (List.range width).find? (fun i => !m.initialized.contains (base+i)) then
    throw s!"uninitialized field {base+i}"

/-- A canonical order keeps a join independent of the order of unrelated writes. -/
def Storage.written (m : Storage) (size base width : Nat) : Storage :=
  {m with initialized := (List.range size).filter fun i =>
    (base ≤ i && i < base + width) || m.initialized.contains i}

theorem Storage.mem_taken (m : Storage) (base width i : Nat) :
    i ∈ (m.taken base width).initialized ↔
      i ∈ m.initialized ∧ (i < base ∨ base+width ≤ i) := by simp [taken]

theorem Storage.mem_written (m : Storage) (size base width i : Nat) :
    i ∈ (m.written size base width).initialized ↔
      i < size ∧ (base ≤ i ∧ i < base+width ∨ i ∈ m.initialized) := by simp [written]

theorem Storage.fresh {m : Storage} {id base width i : Nat} (bound : i < width) (live : Bool) :
    base+i ∉ (m.change id base width live).initialized := by
  simp [change, taken]
  omega

theorem Storage.dead (m : Storage) (id base width : Nat) :
    (m.change id base width false).require id false = .error s!"unallocated local _{id}" := by
  have present : id ∈ (m.change id base width false).vacant := by
    exact mem_retire _ _
  simp [require,present]
  rfl

end Svr.Semantics
