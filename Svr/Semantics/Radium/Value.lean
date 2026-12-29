import Svr.Semantics.Radium.Layout

/-! Memory stores plain bytes, uninitialized bytes and fragments of
pointers. A typed integer read cannot silently strip provenance or read
poison. Pointers require an intact sequence of fragments from one value.
The fragment indices follow Radium val.v. -/
namespace Svr.Semantics.Radium

inductive Byte where
  | plain (b : Fin 256)
  | fragment (p : Loc) (index : Nat)
  | poison
  deriving DecidableEq, Repr

abbrev Value := List Byte

def pointerBytes (p : Loc) : Value :=
  (List.range IntType.usize.width.bytes).reverse.map (.fragment p ·)

def encodePtr (p : Loc) : Option Value :=
  if IntType.usize.contains p.addr then some (pointerBytes p) else none

def decodePtr (v : Value) : Option Loc := do
  let .fragment p _ :: _ := v | none
  guard (IntType.usize.contains p.addr && v == pointerBytes p)
  return p

theorem pointer_roundtrip {p : Loc} {v : Value} (h : encodePtr p = some v) :
    decodePtr v = some p := by
  unfold encodePtr at h
  split at h
  · cases h
    have first : pointerBytes p = .fragment p 7 :: (List.range 7).reverse.map (.fragment p ·) := rfl
    unfold decodePtr
    rw [first]
    simp [*, guard]
  · contradiction

def encodeNat : Nat → Nat → Value
  | 0, _ => []
  | n+1, v => .plain ⟨v % 256, Nat.mod_lt v (by decide)⟩ :: encodeNat n (v / 256)

def decodeNat : Value → Option Nat
  | [] => some 0
  | .plain b :: bs => (decodeNat bs).map (fun rest => b.val + 256 * rest)
  | _ => none

@[simp] theorem encodeNat_length (n v : Nat) : (encodeNat n v).length = n := by
  induction n generalizing v <;> simp [encodeNat, *]

theorem decode_encodeNat {n v : Nat} (h : v < 256 ^ n) :
    decodeNat (encodeNat n v) = some v := by
  induction n generalizing v with
  | zero => simp only [Nat.pow_zero] at h; have : v = 0 := by omega
            simp [encodeNat, decodeNat, this]
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have small : v / 256 < 256 ^ n := (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr h
    simp [encodeNat, decodeNat, ih small, Nat.mod_add_div]

def IntType.bits (ty : IntType) (z : Int) : Int :=
  if z < 0 then z + ty.modulus else z

def IntType.interpret (ty : IntType) (u : Int) : Int :=
  if ty.signed && ty.modulus / 2 ≤ u then u - ty.modulus else u

def IntType.wrap (ty : IntType) (z : Int) := ty.interpret (z % ty.modulus)

def encodeInt (ty : IntType) (z : Int) : Option Value :=
  if ty.contains z then some (encodeNat ty.width.bytes (ty.bits z).toNat) else none

def decodeInt (ty : IntType) (v : Value) : Option Int := do
  guard (v.length == ty.width.bytes)
  return ty.interpret (← decodeNat v)

theorem IntType.bits_spec {ty : IntType} {z : Int} (h : ty.contains z) :
    0 ≤ ty.bits z ∧ ty.bits z < ty.modulus ∧ ty.interpret (ty.bits z) = z := by
  have even := ty.even_modulus
  have pos := ty.modulus_pos
  by_cases negative : z < 0 <;> cases signed : ty.signed <;>
    simp [contains, min, max, signed] at h <;>
    simp [bits, interpret, signed, negative] <;> (try split) <;> omega

theorem int_roundtrip {ty : IntType} {z : Int} {v : Value} (h : encodeInt ty z = some v) :
    v.length = ty.width.bytes ∧ decodeInt ty v = some z := by
  unfold encodeInt at h
  split at h
  · next valid =>
    cases h
    obtain ⟨lo,hi,eq⟩ := IntType.bits_spec valid
    have small : (ty.bits z).toNat < 256 ^ ty.width.bytes := by
      have power : ty.modulus = ((256 ^ ty.width.bytes : Nat) : Int) := by simp [IntType.modulus]
      omega
    simp [decodeInt, guard, decode_encodeNat small, Int.toNat_of_nonneg lo, eq]
  · contradiction

def encodeBool (b : Bool) : Value := [.plain (if b then 1 else 0)]

def decodeBool : Value → Option Bool
  | [.plain b] => if b = 0 then some false else if b = 1 then some true else none
  | _ => none

@[simp] theorem bool_roundtrip (b : Bool) : decodeBool (encodeBool b) = some b := by
  cases b <;> rfl

end Svr.Semantics.Radium
