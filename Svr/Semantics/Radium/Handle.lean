import Svr.Semantics.Radium.Value

/-! An owned pointer travels in eight physical pointer fragments. The
mathematical ABI needs both the numerical address and its allocation
identity. The high half of an observation records provenance. No ordinary
integer load reads a pointer and no numerical address authorizes access. -/
namespace Svr.Semantics.Radium.Handle

def radix : Int := 18446744073709551616

def location (key : Int) : Loc :=
  if key = 0 then .null else ⟨.alloc (key / radix).toNat, key % radix⟩

def observe (p : Loc) : Int :=
  match p.provenance with
  | .alloc n => (n : Int) * radix + p.addr
  | _ => 0

def decode (v : Value) : Option Int := do
  let p ← decodePtr v
  let z := observe p
  guard (location z = p)
  return z

theorem observe_location {z : Int} (lo : 0 ≤ z) : observe (location z) = z := by
  unfold location
  split
  · subst z; rfl
  · simp only [observe,radix]
    omega

theorem location_observe {id : Nat} {addr : Int} (pos : 0 < addr)
    (small : addr < radix) : location (observe ⟨.alloc id,addr⟩) = ⟨.alloc id,addr⟩ := by
  unfold location
  split <;> simp only [observe,radix] at *
  · omega
  · congr 2 <;> omega

theorem contains (z : Int) : IntType.usize.contains (location z).addr = true := by
  change (decide (0 ≤ (location z).addr) && decide ((location z).addr ≤ 18446744073709551615)) = true
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  unfold location
  split <;> simp only [Loc.null,radix] <;> omega

theorem roundtrip {z : Int} (lo : 0 ≤ z) : decode (pointerBytes (location z)) = some z := by
  have valid : encodePtr (location z) = some (pointerBytes (location z)) := by
    simp [encodePtr,contains]
  simp [decode,pointer_roundtrip valid,observe_location lo,guard]

theorem injective {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (same : location x = location y) : x = y :=
  (observe_location hx).symm.trans ((congrArg observe same).trans (observe_location hy))

end Svr.Semantics.Radium.Handle
