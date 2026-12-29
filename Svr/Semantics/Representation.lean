import Svr.Semantics.Scalar
import Svr.Semantics.Radium.Array

/-! The compiler exports scalar ranges. Each occupies the smallest machine
word containing its entire range in the normalized ABI. Tuple fields have
already been flattened and this representation adds no padding. -/
namespace Svr.Rust.Range
open Svr.Semantics.Radium

def word (r : Range) : IntType :=
  let ty := fun w => IntType.mk w (decide (r.lo < 0))
  let covers := fun w => (ty w).contains r.lo && (ty w).contains r.hi
  if covers .w8 then ty .w8
  else if covers .w16 then ty .w16
  else if covers .w32 then ty .w32
  else if covers .w64 then ty .w64
  else ty .w128

def Representable (r : Range) : Prop :=
  r.word.min ≤ r.lo ∧ r.lo ≤ r.hi ∧ r.hi ≤ r.word.max

instance (r : Range) : Decidable r.Representable := by
  unfold Representable
  infer_instance

theorem Representable.encoded {r : Range} {z : Int} (h : r.Representable)
    (fits : r.lo ≤ z ∧ z ≤ r.hi) : r.word.contains z = true := by
  simp only [IntType.contains, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨Int.le_trans h.1 fits.1, Int.le_trans fits.2 h.2.2⟩

end Svr.Rust.Range

namespace Svr.Semantics
open Svr.Rust

def packFields : List Range → List Int → Radium.Chunk
  | ty :: types, v :: rest => Radium.bytes (ty.word.encode v) ++ packFields types rest
  | _, _ => []

theorem packFields_uniform (ty : Range) (xs : List Int) :
    packFields (List.replicate xs.length ty) xs = ty.word.pack xs := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    rw [List.length_cons, List.replicate_succ, packFields, ih]
    rfl

end Svr.Semantics
