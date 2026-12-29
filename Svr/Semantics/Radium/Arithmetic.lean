import Svr.Semantics.Radium.Value

/-! Radium separates ordinary machine arithmetic from the overflow test.
For addition, subtraction and multiplication both are determined by the
mathematical result and the destination integer type. -/
namespace Svr.Semantics.Radium.IntType

def overflowing (ty : IntType) (n : Int) : Int × Bool :=
  (ty.wrap n, !ty.contains n)

theorem wrap_contains (ty : IntType) (n : Int) : ty.contains (ty.wrap n) = true := by
  have lo := Int.emod_nonneg n (Int.ne_of_gt ty.modulus_pos)
  have hi := Int.emod_lt_of_pos n ty.modulus_pos
  have even := ty.even_modulus
  cases signed : ty.signed <;> simp [contains, min, max, wrap, interpret, signed] <;>
    (try split) <;> omega

theorem wrap_of_fits {ty : IntType} {n : Int} (h : ty.contains n) : ty.wrap n = n := by
  obtain ⟨lo,hi,back⟩ := bits_spec h
  have eq : ty.bits n % ty.modulus = n % ty.modulus := by
    unfold bits
    split <;> simp
  rw [wrap, ← eq, Int.emod_eq_of_lt lo hi, back]

theorem overflowing_of_fits {ty : IntType} {n : Int} (h : ty.contains n) :
    ty.overflowing n = (n,false) := by
  simp [overflowing, wrap_of_fits h, h]

theorem no_overflow_iff (ty : IntType) (n : Int) :
    (ty.overflowing n).2 = false ↔ ty.contains n = true := by
  simp [overflowing]

end Svr.Semantics.Radium.IntType
