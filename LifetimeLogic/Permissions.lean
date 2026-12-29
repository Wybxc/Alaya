import Lean.ToExpr

/-! Executable exclusive permissions over finite ranges of storage. The
client selects the loan identifiers and program points. Expiration is a
request to return a permission, and can fail if a child is still live. -/
namespace LifetimeLogic

structure Span where
  base : Nat
  width : Nat
  deriving DecidableEq, Repr, Lean.ToExpr

def Span.overlaps (a b : Span) : Bool :=
  a.base < b.base + b.width && b.base < a.base + a.width

inductive Token where
  | input (id : Nat)
  | loan (id : Nat)
  | projection (id : Nat)
  deriving DecidableEq, Repr, Lean.ToExpr

structure Permission where
  token : Token
  parent : Option Token
  holder : Nat
  footprint : Span
  view : Span
  ready : Bool
  deriving DecidableEq, Repr, Lean.ToExpr

abbrev Permissions := List Permission

namespace Permissions

def lookup (ps : Permissions) (holder : Nat) : Except String Permission := do
  let some p := ps.find? (·.holder == holder) | throw s!"no live loan for _{holder}"
  unless p.ready do throw s!"loan for _{holder} is not activated"
  return p

/-- Reserving a subloan suspends exclusive access to its footprint.
Disjoint fields can still be lent out separately. -/
def available (ps : Permissions) (parent : Option Token) (span : Span) : Bool :=
  !ps.any fun p => p.parent == parent && p.footprint.overlaps span

/-- A reservation permits shared reads through the parent until activation.
The reserved holder itself cannot be used yet. Sealed projections always
block the parent, including before recovery. -/
def readable (ps : Permissions) (parent : Option Token) (span : Span) : Bool :=
  !ps.any fun p => p.parent == parent && p.footprint.overlaps span &&
    match p.token with
    | .loan _ => p.ready
    | _ => true

def resolve (ps : Permissions) (holder : Option Nat) (offset width : Nat)
    (allowed : Permissions → Option Token → Span → Bool) :
    Except String (Option Token × Span) := do
  let (parent, span) ← match holder with
    | none => pure (none, ⟨offset, width⟩)
    | some h => do
      let p ← lookup ps h
      unless offset + width ≤ p.view.width do throw "access outside borrowed place"
      pure (some p.token, ⟨p.view.base + offset, width⟩)
  if width > 0 && !allowed ps parent span then throw "access to a suspended place"
  return (parent, span)

def access (ps : Permissions) (holder : Option Nat) (offset width : Nat) :=
  resolve ps holder offset width available

def read (ps : Permissions) (holder : Option Nat) (offset width : Nat) :=
  resolve ps holder offset width readable

def grant (ps : Permissions) (id : Token) (holder : Nat) (parent : Option Nat)
    (offset width : Nat) (ready : Bool) : Except String Permissions := do
  if width == 0 || ps.any (fun p => p.token == id || p.holder == holder) then
    throw "duplicate or empty loan"
  let (owner, span) ← access ps parent offset width
  return ⟨id, owner, holder, span, span, ready⟩ :: ps

def activate (ps : Permissions) (id : Nat) : Except String Permissions := do
  let some p := ps.find? (·.token == .loan id) | throw "activation without reservation"
  if p.ready then throw "loan activated twice"
  return ps.map fun q => if q.token == p.token then {q with ready := true} else q

/-- A sealed projection cannot be read, reborrowed or moved until its
exclusive capability is recovered. Recovery consumes the seal once. -/
def recover (ps : Permissions) (src dst : Nat) : Except String Permissions := do
  let some p := ps.find? (·.holder == src) | throw "unknown sealed projection"
  unless p.token == .projection src && !p.ready do throw "expected a sealed projection"
  if ps.any (·.holder == dst) then throw "overwriting a live reference"
  return ps.map fun q =>
    if q.token == p.token then {q with holder := dst, ready := true} else q

/-- Move, or narrow to the subplace returned by a callee. The rest of
the original reservation stays suspended until this loan is returned. -/
def transfer (ps : Permissions) (src dst : Nat) (part : Option Span := none) :
    Except String Permissions := do
  let p ← lookup ps src
  if ps.any (·.holder == dst) then throw "overwriting a live reference"
  let view := part.getD ⟨0, p.view.width⟩
  if view.width == 0 then throw "empty returned loan"
  let (_, sub) ← access ps (some src) view.base view.width
  return ps.map fun q => if q.token == p.token then {q with holder := dst, view := sub} else q

def release (ps : Permissions) (id : Nat) : Except String Permissions := do
  let some p := ps.find? (·.token == .loan id) | throw "loan is not live"
  unless p.ready do throw "loan has not been activated"
  if ps.any (·.parent == some (.loan id)) then throw "return with a live child"
  return ps.filter (·.token != .loan id)

/-- End events may occur on a path on which some of the loans never
started. Intersect with live permissions, newest first, at that point. -/
def ending (ps : Permissions) (ids : List Nat) : List Nat :=
  ps.filterMap fun p => match p.token with
    | .loan id => if ids.contains id then some id else none
    | .input _ | .projection _ => none

def expire (ps : Permissions) (ids : List Nat) : Except String Permissions :=
  (ending ps ids).foldlM release ps

private theorem release_spec {ps next : Permissions} {id : Nat} (h : release ps id = .ok next) :
    next = ps.filter (·.token != .loan id) ∧ (∀ p ∈ ps, p.parent ≠ some (.loan id)) := by
  unfold release at h
  split at h <;> simp [Except.bind, Bind.bind, Pure.pure, Except.pure] at h
  split at h <;> simp_all
  split at h <;> simp_all

theorem released {ps next : Permissions} {id : Nat} (h : release ps id = .ok next) :
    ∀ p ∈ next, p.token ≠ .loan id := by simp [(release_spec h).1]

theorem suspended {ps : Permissions} {owner : Option Token} {r : Span}
    (p : Permission) (mem : p ∈ ps) (parent : p.parent = owner)
    (overlap : p.footprint.overlaps r) : available ps owner r = false := by
  simp [available]
  exact ⟨p, mem, parent, overlap⟩

theorem no_live_child {ps next : Permissions} {id : Nat} (h : release ps id = .ok next) :
    ∀ p ∈ ps, p.parent ≠ some (.loan id) := (release_spec h).2

/-- Releasing the last overlapping child restores access to its parent.
Unrelated, disjoint loans do not have to end at this point. -/
theorem restored {ps next : Permissions} {id : Nat} {owner : Option Token} {span : Span}
    (h : release ps id = .ok next)
    (only : ∀ p ∈ ps, p.parent = owner → p.footprint.overlaps span → p.token = .loan id) :
    available next owner span = true := by
  simp [available, (release_spec h).1]
  intro p mem ne parent
  exact Bool.eq_false_iff.mpr fun overlap => ne (only p mem parent overlap)

end Permissions
end LifetimeLogic
