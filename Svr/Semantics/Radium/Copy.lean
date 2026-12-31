import Svr.Semantics.Radium.Region

/-! A non-overlapping copy operates on bytes, including poison. The
source and destination require alignment and bounds even for a count of
zero. Distinct ranges in the same allocation are permitted. -/
namespace Svr.Semantics.Radium.Region

instance (a b : Region) : Decidable (a.Apart b) := by
  unfold Apart
  infer_instance

def copy (h : Heap) (src dst : Loc) (l : Layout) (count : Nat) : Option Heap := do
  let a : Region := ⟨src,l.array count⟩
  let b : Region := ⟨dst,l.array count⟩
  guard (a.Apart b)
  b.write h (← a.read h)

end Svr.Semantics.Radium.Region
