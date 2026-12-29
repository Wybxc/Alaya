import Svr.Semantics.Radium.Typed

/-! A homogeneous owner occupies successive, equally sized scalar fields.
Reads and writes use the same byte operations as the general heap. -/
namespace Svr.Semantics.Radium.IntType

def encode (ty : IntType) (z : Int) : Value :=
  (encodeInt ty z).getD (List.replicate ty.width.bytes .poison)

@[simp] theorem encode_length (ty : IntType) (z : Int) : (ty.encode z).length = ty.width.bytes := by
  unfold encode
  cases h : encodeInt ty z with
  | none => simp
  | some v => exact (int_roundtrip h).1

theorem encode_ok {ty : IntType} {z : Int} (h : ty.contains z) :
    encodeInt ty z = some (ty.encode z) := by
  simp [encode, encodeInt, h]

def pack (ty : IntType) (xs : List Int) : Chunk := xs.flatMap fun z => bytes (ty.encode z)

@[simp] theorem pack_length (ty : IntType) (xs : List Int) :
    (ty.pack xs).length = xs.length * ty.width.bytes := by
  induction xs with
  | nil => simp [pack]
  | cons z xs ih =>
    change (bytes (ty.encode z) ++ ty.pack xs).length = _
    simp [ih, Nat.add_mul, Nat.add_comm]

theorem pack_append (ty : IntType) (a b : List Int) :
    ty.pack (a ++ b) = ty.pack a ++ ty.pack b := by simp [pack]

def readAt (ty : IntType) (data : Chunk) (i : Nat) : Option Int := do
  let (z,_) ← (OpType.int ty).load data .sc (i * ty.width.bytes)
  return z

def writeAt (ty : IntType) (data : Chunk) (i : Nat) (z : Int) : Option Chunk :=
  (OpType.int ty).store data .sc (i * ty.width.bytes) z

theorem readAt_bytes (ty : IntType) (pre post : Chunk) (i : Nat)
    (pos : pre.length = i * ty.width.bytes) (z : Int) (fits : ty.contains z) :
    ty.readAt (pre ++ bytes (ty.encode z) ++ post) i = some z := by
  have loaded := OpType.load_at (.int ty) pre post z (encode_ok fits) (ty.encode_length z)
  rw [readAt, ← pos, loaded]
  rfl

theorem readAt_field (ty : IntType) (pre post : List Int) (v : Int) (fits : ty.contains v) :
    ty.readAt (ty.pack (pre ++ v :: post)) pre.length = some v := by
  have loaded := ty.readAt_bytes (ty.pack pre) (ty.pack post) pre.length (ty.pack_length pre) v fits
  rw [List.append_assoc] at loaded
  rw [pack_append]
  exact loaded

theorem writeAt_field (ty : IntType) (pre post : List Int) (v z : Int) (fits : ty.contains z) :
    ty.writeAt (ty.pack (pre ++ v :: post)) pre.length z =
      some (ty.pack (pre ++ z :: post)) := by
  have written := OpType.store_at (.int ty) (ty.pack pre) (ty.pack post) (ty.encode v) z
    (encode_ok fits) (by simp)
  rw [pack_length, List.append_assoc, List.append_assoc] at written
  rw [pack_append, pack_append]
  exact written

private theorem split_field {xs : List Int} {i : Nat} (h : i < xs.length) :
    ∃ (pre : List Int) (v : Int) (post : List Int), xs = pre ++ v :: post ∧ i = pre.length := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨[], x, xs, rfl, rfl⟩
    | succ i =>
      obtain ⟨pre, v, post, rfl, rfl⟩ := ih (Nat.lt_of_succ_lt_succ h)
      exact ⟨x :: pre, v, post, rfl, rfl⟩

theorem readAt_pack (ty : IntType) (xs : List Int) (i : Nat)
    (fits : ∀ z ∈ xs, ty.contains z = true) : ty.readAt (ty.pack xs) i = xs[i]? := by
  by_cases bound : i < xs.length
  · obtain ⟨pre, v, post, rfl, rfl⟩ := split_field bound
    simpa using ty.readAt_field pre post v (fits v (by simp))
  · have pos : 0 < ty.width.bytes := Nat.pow_pos (by decide)
    have le := Nat.mul_le_mul_right ty.width.bytes (Nat.le_of_not_gt bound)
    have outside : ¬i * ty.width.bytes + ty.width.bytes ≤ (ty.pack xs).length := by
      rw [pack_length]
      omega
    simp only [readAt, OpType.load, OpType.layout, layout, Width.layout, load, guard, outside, ↓reduceIte, List.getElem?_eq_none (by omega : xs.length ≤ i)]
    rfl

theorem writeAt_pack (ty : IntType) (xs : List Int) (i : Nat) (bound : i < xs.length)
    (z : Int) (fits : ty.contains z) :
    ty.writeAt (ty.pack xs) i z = some (ty.pack (xs.set i z)) := by
  obtain ⟨pre, v, post, rfl, rfl⟩ := split_field bound
  simpa using ty.writeAt_field pre post v z fits

private def readPrefix (ty : IntType) (data : Chunk) : Nat → Option (List Int)
  | 0 => some []
  | n + 1 => do
    let pre ← readPrefix ty data n
    let v ← ty.readAt data n
    return pre ++ [v]

/-- A release observes every field. A partial word, a conflicting lock or
an invalid byte in any field prevents publication. -/
def readAll (ty : IntType) (data : Chunk) : Option (List Int) := do
  guard (data.length % ty.width.bytes = 0)
  readPrefix ty data (data.length / ty.width.bytes)

theorem readAll_pack (ty : IntType) (xs : List Int) (fits : ∀ z ∈ xs, ty.contains z = true) :
    ty.readAll (ty.pack xs) = some xs := by
  have prefixResult (n : Nat) (h : n ≤ xs.length) :
      readPrefix ty (ty.pack xs) n = some (xs.take n) := by
    induction n with
    | zero => simp [readPrefix]
    | succ i ih =>
      have bound : i < xs.length := h
      rw [readPrefix, ih (Nat.le_of_lt bound), readAt_pack _ _ _ fits,
        List.getElem?_eq_getElem bound, List.take_succ_eq_append_getElem bound]
      rfl
  have pos : 0 < ty.width.bytes := Nat.pow_pos (by decide)
  simp [readAll, guard, Nat.mul_div_cancel _ pos, prefixResult]

end Svr.Semantics.Radium.IntType
