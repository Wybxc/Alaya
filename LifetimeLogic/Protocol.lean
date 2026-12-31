import LifetimeLogic.Permissions

/-! Relational rules for the borrow graph. The premises quantify
over parents and interfering children independently of the list searches
performed by the executable checker. -/
namespace LifetimeLogic
open Permissions

/-- Reads may overlap with other shared loans or an inactive two-phase
reservation. Exclusive actions require a clear footprint. -/
def Compatible (shared : Bool) (p : Permission) : Prop :=
  shared = true ∧ (p.readOnly = true ∨ (p.ready = false ∧ ∃ id, p.token = .loan id))

def Permitted (ps : Permissions) (shared : Bool) (holder : Option Nat)
    (offset width : Nat) (owner : Option Token) (span : Span) : Prop :=
  ((holder = none ∧ owner = none ∧ span = ⟨offset, width⟩) ∨
    ∃ p ∈ ps, holder = some p.holder ∧ p.ready = true ∧
      (p.readOnly = true → shared = true) ∧ owner = some p.token ∧
      offset + width ≤ p.view.width ∧ span = ⟨p.view.base + offset, width⟩) ∧
  ∀ child ∈ ps, child.parent = owner → width > 0 → child.footprint.overlaps span →
    Compatible shared child

/-- A command contains no machine values. Access and reservation commands
carry the actual address supplied by the language semantics. -/
inductive Operation where
  | access (shared : Bool) (holder : Option Nat) (offset : Nat) (span : Span)
  | borrow (id : Token) (holder : Nat) (parent : Option Nat) (offset : Nat)
      (span : Span) (ready shared : Bool)
  | activate (id : Nat)
  | recover (src dst : Nat)
  | move (src dst : Nat) (part : Option Span)
  | release (id : Nat)
  deriving Lean.ToExpr, Repr

inductive Legal (ps : Permissions) : Operation → Permissions → Prop where
  | access {shared holder offset span owner} :
      Permitted ps shared holder offset span.width owner span →
      Legal ps (.access shared holder offset span) ps
  | borrow {id holder parent offset span ready shared owner} :
      span.width ≠ 0 → (∀ p ∈ ps, p.token ≠ id ∧ p.holder ≠ holder) →
      (shared = true → ready = true) → Permitted ps shared parent offset span.width owner span →
      Legal ps (.borrow id holder parent offset span ready shared)
        (⟨id, owner, holder, span, span, ready, shared⟩ :: ps)
  | activate {id p} : p ∈ ps → p.token = .loan id → p.ready = false →
      (∀ q ∈ ps, conflicts p q = false) →
      Legal ps (.activate id)
        (ps.map fun q => if q.token == p.token then {q with ready := true} else q)
  | recover {src dst p} : p ∈ ps → p.holder = src → p.token = .projection src →
      p.ready = false → (∀ q ∈ ps, q.holder ≠ dst) →
      Legal ps (.recover src dst)
        (ps.map fun q => if q.token == p.token then {q with holder := dst, ready := true} else q)
  | move {src dst part p sub owner} {v : Span} :
      p ∈ ps → p.holder = src → p.ready = true → (∀ q ∈ ps, q.holder ≠ dst) →
      v = (part : Option Span).getD ⟨0, p.view.width⟩ →
      v.width ≠ 0 → Permitted ps false (some src) v.base v.width owner sub →
      Legal ps (.move src dst part)
        (ps.map fun q => if q.token == p.token then {q with holder := dst, view := sub} else q)
  | release {id p} : p ∈ ps → p.token = .loan id → p.ready = true →
      (∀ q ∈ ps, q.parent ≠ some (.loan id)) →
      Legal ps (.release id) (ps.filter (·.token != .loan id))

inductive Trace : Permissions → List Operation → Permissions → Prop where
  | nil (ps) : Trace ps [] ps
  | cons {ps qs rs op ops} : Legal ps op qs → Trace qs ops rs → Trace ps (op :: ops) rs

def Operation.apply (ps : Permissions) : Operation → Except String Permissions
  | .access shared h off span => do
    let (_, found) ← (if shared then read else Permissions.access) ps h off span.width
    if found != span then throw "access does not match runtime address"
    return ps
  | .borrow id h parent off span ready shared => do
    let next ← grant ps id h parent off span.width ready shared
    unless next.head?.map Permission.view == some span do
      throw "borrow does not match runtime address"
    return next
  | .activate id => Permissions.activate ps id
  | .recover src dst => Permissions.recover ps src dst
  | .move src dst part => transfer ps src dst part
  | .release id => Permissions.release ps id

def replay (ps : Permissions) (ops : List Operation) := ops.foldlM Operation.apply ps

end LifetimeLogic
