import LifetimeLogic
import Alaya.Language.Audit

/-! Check the state machine independently of Rust and the proof checker. -/
open LifetimeLogic Permissions

namespace LifetimeLogicTest.Permissions

private def children : Except String Permissions := do
  let ps ← grant [] (.input 1) 1 none 0 2 true
  let ps ← grant ps (.loan 0) 2 (some 1) 0 1 true
  let ps ← grant ps (.loan 1) 3 (some 1) 1 1 false
  grant ps (.loan 2) 4 (some 2) 0 1 true

example : (children >>= (release · 0)) = .error "return with a live child" := rfl
example : (children >>= (access · (some 2) 0 1)) = .error "access to a suspended place" := rfl
example : (children >>= (access · (some 3) 0 1)) = .error "loan for _3 is not activated" := rfl
example : (children >>= (read · (some 1) 1 1)) = .ok (some (.input 1), ⟨1,1⟩) := rfl
example : (children >>= (access · (some 1) 1 1)) = .error "access to a suspended place" := rfl
example : (do
    let ps ← activate (← children) 1
    read ps (some 1) 1 1) = .error "access to a suspended place" := rfl

-- A pair of simultaneous end events need not be ordered by loan number.
example : (do
    let ps ← activate (← children) 1
    let ps ← expire ps [0, 2]
    let (_, left) ← access ps (some 1) 0 1
    let (_, right) ← access ps (some 3) 0 1
    pure (left, right)) = .ok (⟨0,1⟩, ⟨1,1⟩) := rfl

private def readers : Except String Permissions := do
  let ps ← grant [] (.input 1) 1 none 0 3 true
  let ps ← grant ps (.loan 0) 2 (some 1) 0 2 true true
  let ps ← grant ps (.loan 1) 3 (some 1) 1 1 true true
  grant ps (.loan 2) 4 (some 2) 0 2 true true

example : (readers >>= (read · (some 1) 1 1)) = .ok (some (.input 1),⟨1,1⟩) := rfl
example : (readers >>= (read · (some 4) 0 2)) = .ok (some (.loan 2),⟨0,2⟩) := rfl
example : (readers >>= (access · (some 1) 2 1)) = .ok (some (.input 1),⟨2,1⟩) := rfl
example : (readers >>= (access · (some 1) 1 1)) = .error "access to a suspended place" := rfl
example : (readers >>= (access · (some 3) 0 1)) = .error "exclusive access through a shared loan" := rfl
example : (readers >>= (grant · (.loan 3) 5 (some 4) 0 1 true)) =
    .error "exclusive access through a shared loan" := rfl
example : (readers >>= (release · 0)) = .error "return with a live child" := rfl
example : (do
    let ps ← expire (← readers) [2,0]
    access ps (some 1) 1 1) = .error "access to a suspended place" := rfl
example : (do
    let ps ← expire (← readers) [0,1,2]
    access ps (some 1) 0 3) = .ok (some (.input 1),⟨0,3⟩) := rfl

private def reserved : Except String Permissions := do
  let ps ← grant [] (.loan 0) 1 none 0 2 false
  grant ps (.loan 1) 2 none 1 1 true true

example : (reserved >>= (activate · 0)) = .error "activation with an overlapping loan" := rfl
example : (do
    let ps ← release (← reserved) 1
    let ps ← activate ps 0
    access ps (some 1) 0 2) = .ok (some (.loan 0),⟨0,2⟩) := rfl

private def sealedField : Except String Permissions := do
  let ps ← grant [] (.input 1) 1 none 0 2 true
  grant ps (.projection 2) 2 (some 1) 1 1 false

example : (sealedField >>= (access · (some 2) 0 1)) =
    .error "loan for _2 is not activated" := rfl
example : (do
    let ps ← recover (← sealedField) 2 3
    access ps (some 3) 0 1) = .ok (some (.projection 2), ⟨1,1⟩) := rfl
example : (do
    let ps ← recover (← sealedField) 2 3
    recover ps 2 4) = .error "unknown sealed projection" := rfl

-- Returning a field narrows the view, never the suspended footprint.
private def narrowed : Except String Permissions := do
  let ps ← grant [] (.input 1) 1 none 0 2 true
  let ps ← grant ps (.loan 0) 4 (some 1) 0 2 true
  transfer ps 4 3 (some ⟨1,1⟩)

example : (narrowed >>= (access · (some 3) 0 1)) = .ok (some (.loan 0), ⟨1,1⟩) := rfl
example : (narrowed >>= (access · (some 1) 0 1)) = .error "access to a suspended place" := rfl
example : (do
    let ps ← release (← narrowed) 0
    access ps (some 1) 0 2) = .ok (some (.input 1), ⟨0,2⟩) := rfl

-- A transfer carries no final value. Expiry reads just the narrowed
-- field from the store then in force, even if both fields have changed.
def owner : Permission := ⟨.input 1, none, 1, ⟨0,2⟩, ⟨0,2⟩, true, false⟩
def field : Permission := ⟨.loan 0, some (.input 1), 3, ⟨0,2⟩, ⟨1,1⟩, true, false⟩

example : narrowed = .ok [field, owner] := rfl

theorem transfer_pending (k : Region) (s : Nat → Int) :
    Observed k s [{field with holder := 4, view := ⟨0,2⟩}, owner]
      [.move 4 3 (some ⟨1,1⟩)] [field, owner] [] :=
  .pending (qs := [field,owner]) (apply_sound rfl) rfl (.nil _)

theorem field_expiry (k : Region) (s : Nat → Int) :
    Observed k s [field, owner] [.release 0] [owner] [⟨k, 0, ⟨1,1⟩, [s 1]⟩] :=
  .release (p := field) (qs := [owner]) (apply_sound rfl) (by simp) rfl (.nil _)

theorem only_field {k : Region} {s : Nat → Int} {finals}
    (h : Observed k s [field, owner] [.release 0] [owner] finals) :
    finals = [⟨k, 0, ⟨1,1⟩, [s 1]⟩] := by
  cases h with
  | pending _ eq => contradiction
  | release _ mem id later =>
    cases later
    rcases List.mem_cons.mp mem with rfl | other
    · rfl
    · cases List.mem_singleton.mp other
      contradiction

-- The older sibling may end while the newer one remains active.

example : (do
    let ps ← activate (← children) 1
    let ps ← expire ps [0,2]
    access ps (some 1) 1 1) = .error "access to a suspended place" := rfl

example : Operation.apply [] (.borrow (.loan 0) 2 none 1 ⟨0,1⟩ true false) =
    .error "borrow does not match runtime address" := rfl
example : Operation.apply [] (.access false none 0 ⟨1,1⟩) =
    .error "access does not match runtime address" := rfl

run_meta Alaya.Language.audit [``lookup_sound, ``resolve_sound, ``apply_sound, ``replay_sound,
  ``Realizes.empty, ``Realizes.located, ``Trace.observe, ``Observed.trace, ``Observed.ids,
  ``Observed.reads, ``transfer_pending, ``field_expiry, ``only_field, ``stale, ``restored,
  ``no_live_child, ``Permitted.sharedOnly, ``Permitted.unborrowed, ``Included.lender,
  ``Included.spatial, ``Included.cannotRelease, ``Included.cannotWrite]

end LifetimeLogicTest.Permissions
