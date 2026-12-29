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

abbrev Representable (types : List Range) := ∀ r ∈ types, r.Representable

def snapshot (s : Store) (base count : Nat) : List Int :=
  (List.range' base count).map s

def ofFields (xs : List Int) : Store := fun i => xs[i]?.getD 0

/-- All fields are read from the same block. Reject both truncated data and
any extra bytes past the declared layout, including for zero-width tuples. -/
def unpackFields : List Range → Radium.Chunk → Option (List Int)
  | [], data => if data.isEmpty then some [] else none
  | ty :: types, data => do
    guard ty.Representable
    let (v, _) ← Radium.load data .sc 0 ty.word.width.bytes
    let z ← Radium.decodeInt ty.word v
    guard (ty.lo ≤ z ∧ z ≤ ty.hi)
    return z :: (← unpackFields types (data.drop ty.word.width.bytes))

theorem unpack_snapshot {s : Store} {base : Nat} {types : List Range}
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
    have loaded := Radium.load_at [] rest (ty.word.encode (s base))
    simp only [List.length_nil, List.nil_append, Radium.IntType.encode_length] at loaded
    have read := (Radium.int_roundtrip (Radium.IntType.encode_ok (word.encoded ⟨lo,hi⟩))).2
    have drop : (Radium.bytes (ty.word.encode (s base)) ++ rest).drop ty.word.width.bytes = rest := by
      simp
    have snap : snapshot s base (ty :: types).length =
        s base :: snapshot s (base + 1) types.length := by
      simp [snapshot, List.range'_succ]
    rw [snap, packFields, unpackFields]
    change unpackFields types rest = _ at tail
    unfold rest at loaded drop tail
    simp [guard, word, loaded, drop, read, lo, hi, tail]

theorem snapshot_fields (xs : List Int) : snapshot (ofFields xs) 0 xs.length = xs := by
  apply List.ext_getElem
  · simp [snapshot]
  · intro i _ bound
    simp [snapshot, ofFields, bound]

theorem snapshot_update (s : Store) (base : Nat) (xs : List Int) :
    snapshot (update s base xs.length (ofFields xs)) base xs.length = xs := by
  apply List.ext_getElem
  · simp [snapshot]
  · intro i _ bound
    simp [snapshot, ofFields, update, bound]

/-- Each assignment and return crosses the scalar representation boundary.
The next store is reconstructed from the bytes which actually decoded. -/
def storeValues (xs : List Int) (types : List Range) : Option Store := do
  guard (xs.length = types.length)
  return ofFields (← unpackFields types (packFields types xs))

def materialize (s : Store) (xs : List Scalar) (types : List Range) : Option Store :=
  storeValues (xs.map (Scalar.eval s)) types

theorem materialize_return {s : Store} {xs : List Scalar} {types : List Range}
    (native : Representable types) (width : xs.length = types.length)
    (ok : fits (values s xs) 0 types) : materialize s xs types = some (values s xs) := by
  have packed := unpack_snapshot native ok
  have snap : snapshot (values s xs) 0 types.length = xs.map (Scalar.eval s) := by
    rw [← width]
    simpa only [List.length_map] using! snapshot_fields (xs.map (Scalar.eval s))
  rw [snap] at packed
  simp only [materialize, storeValues, List.length_map, guard, width, ↓reduceIte, packed]
  rfl

theorem materialize_assign {s : Store} {xs : List Scalar} {types : List Range} {base : Nat}
    (native : Representable types) (width : types.length = xs.length)
    (ok : fits (update s base xs.length (values s xs)) base types) :
    materialize s xs types = some (values s xs) := by
  have packed := unpack_snapshot native ok
  have snap : snapshot (update s base xs.length (values s xs)) base types.length =
      xs.map (Scalar.eval s) := by
    rw [width]
    simpa only [List.length_map] using! snapshot_update s base (xs.map (Scalar.eval s))
  rw [snap] at packed
  simp only [materialize, storeValues, List.length_map, guard, width, ↓reduceIte, packed]
  rfl

end Svr.Semantics
