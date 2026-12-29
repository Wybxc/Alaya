import BorrowTest.Borrow.Pointer

namespace BorrowTest.Borrow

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

run_meta Alaya.Language.audit [``Negative.invalid_provenance,
  ``Negative.no_write, ``Negative.out_of_bounds, ``Negative.unaligned, ``Negative.field_mismatch,
  ``Negative.suspended]

end BorrowTest.Borrow
