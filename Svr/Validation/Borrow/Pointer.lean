import Svr.Validation.Borrow.Triple

/-! A live allocation contains two initialized i32 places. The semantics
admits either ordering. Source field projection supplies the layout offset.
There are no pointer casts, arithmetic, forged provenance or deallocation
instructions in this language. -/
namespace Svr.Borrow

/-- The field at the lower address. Both orders satisfy our obligations. -/
structure Layout where
  leading : Side
  deriving Repr

def offset (l : Layout) (i : Side) : Nat := if i = l.leading then 0 else 4

structure Pointer where
  provenance : Region
  field : Side
  byte : Nat
  writable : Bool
  deriving Repr

def borrowField (s : State) (i : Side) : Except Fault State :=
  if s.phase = .parent then .ok {s with phase := .field i .primary}
  else .error .unauthorized

def address (l : Layout) (s : State) (i : Side) : Except Fault Pointer :=
  if s.phase = .parent then .ok ⟨s.region, i, offset l i, true⟩
  else .error .unauthorized

/-- Forming an exclusive reference consumes the current pair permission.
A stale raw address is insufficient even when it points inside the pair. -/
def deref (l : Layout) (s : State) (ptr : Pointer) : Except Fault State :=
  if ptr.provenance ≠ s.region then .error .dangling
  else if !ptr.writable then .error .readOnly
  else if ptr.byte + 4 > 8 then .error .outOfBounds
  else if ptr.byte % 4 ≠ 0 then .error .misaligned
  else if ptr.byte ≠ offset l ptr.field then .error .wrongField
  else borrowField s ptr.field

def rawBorrow (l : Layout) (s : State) (i : Side) : Except Fault State :=
  address l s i >>= deref l s

theorem projected (l : Layout) (s : State) (i : Side) : rawBorrow l s i = borrowField s i := by
  by_cases h : s.phase = .parent
  · by_cases order : i = l.leading <;>
      simp [rawBorrow, address, deref, offset, h, order, Bind.bind, Except.bind]
  · simp [rawBorrow, address, borrowField, h, Bind.bind, Except.bind]

theorem deref_safe {l : Layout} {s t : State} {ptr : Pointer}
    (h : deref l s ptr = .ok t) :
    ptr.provenance = s.region ∧ ptr.writable = true ∧ ptr.byte + 4 ≤ 8 ∧
    ptr.byte % 4 = 0 ∧ ptr.byte = offset l ptr.field ∧
    s.phase = .parent ∧ t = {s with phase := .field ptr.field .primary} := by
  simp only [deref, borrowField] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  simp_all

theorem no_alias {l : Layout} {s t : State} {a : Pointer} (b : Pointer)
    (h : deref l s a = .ok t) : ∀ u, deref l t b ≠ .ok u := by
  intro u ok
  have phase := (deref_safe ok).2.2.2.2.2.1
  rw [(deref_safe h).2.2.2.2.2.2] at phase
  contradiction

namespace Negative
private def l : Layout := ⟨.left⟩
private def region : Region := ⟨1, 2⟩
private def pair := init region (1, 2)
private def p : Pointer := ⟨region, .right, 4, true⟩

theorem invalid_provenance : deref l pair {p with provenance := ⟨1,1⟩} = .error .dangling := rfl
theorem no_write : deref l pair {p with writable := false} = .error .readOnly := rfl
theorem out_of_bounds : deref l pair {p with byte := 8} = .error .outOfBounds := rfl
theorem unaligned : deref l pair {p with byte := 2} = .error .misaligned := rfl
theorem field_mismatch : deref l pair {p with byte := 0} = .error .wrongField := rfl
theorem suspended : deref l (loan region (1, 2) .right) p = .error .unauthorized := rfl

end Negative

run_meta Alaya.Language.audit [``projected, ``deref_safe, ``no_alias, ``Negative.invalid_provenance,
  ``Negative.no_write, ``Negative.out_of_bounds, ``Negative.unaligned, ``Negative.field_mismatch,
  ``Negative.suspended]

end Svr.Borrow
