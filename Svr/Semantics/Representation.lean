import Svr.Semantics.Scalar
import Svr.Semantics.Radium.Array

/-! Padding-free serialization for transport between a mathematical caller
and the verifier. Native loads and stores use the actual field offsets. -/
namespace Svr.Semantics
open Svr.Rust

def packFields : List ScalarType → List Int → Radium.Chunk
  | ty :: types, v :: rest => Radium.bytes (ty.word.encode v) ++ packFields types rest
  | _, _ => []

theorem packFields_uniform (ty : ScalarType) (xs : List Int) :
    packFields (List.replicate xs.length ty) xs = ty.word.pack xs := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    rw [List.length_cons, List.replicate_succ, packFields, ih]
    rfl

/-- All fields are read from the same block. Reject both truncated data and
any extra bytes past the declared layout, including for zero-width tuples. -/
def unpackFields : List ScalarType → Radium.Chunk → Option (List Int)
  | [], data => if data.isEmpty then some [] else none
  | ty :: types, data => do
    guard ty.Representable
    let z ← ty.word.readAt data 0
    guard (ty.lo ≤ z ∧ z ≤ ty.hi)
    return z :: (← unpackFields types (data.drop ty.word.width.bytes))

theorem unpack_snapshot {s : Values} {base : Nat} {types : List ScalarType}
    (native : Representable types) (ok : fits s base types) :
    unpackFields types (packFields types (snapshot s base types.length)) =
      some (snapshot s base types.length) := by
  induction types generalizing base with
  | nil => rfl
  | cons ty types ih =>
    obtain ⟨lo, hi, valid⟩ := ok
    have word := native ty (by simp)
    have tail := ih (fun t h => native t (by simp [h])) valid
    let rest := packFields types (snapshot s (base + 1) types.length)
    have loaded := ty.word.readAt_bytes [] rest 0 (by simp) (s base) (word.encoded ⟨lo,hi⟩)
    simp only [List.nil_append] at loaded
    have drop : (Radium.bytes (ty.word.encode (s base)) ++ rest).drop ty.word.width.bytes = rest := by
      simp
    have snap : snapshot s base (ty :: types).length =
        s base :: snapshot s (base + 1) types.length := by
      simp [snapshot, List.range'_succ]
    rw [snap, packFields, unpackFields]
    change unpackFields types rest = _ at tail
    unfold rest at loaded drop tail
    simp [guard, word, loaded, drop, lo, hi, tail]

end Svr.Semantics
