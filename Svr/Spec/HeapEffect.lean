import Lean.ToExpr

/-! A public heap effect is independent of termination. An unchanged
allocation map still permits writing through a loan. A zero-cost heap
effect permits retiring blocks. A positive bound includes alignment,
and covers both address space and the new identities used by allocation. -/
namespace Svr.Spec

inductive HeapEffect where
  | stable
  | heap (budget : Nat)
  deriving Repr, Inhabited, DecidableEq, Lean.ToExpr

namespace HeapEffect

def units : HeapEffect → Nat
  | .stable => 0
  | .heap n => n

def rank : HeapEffect → Nat
  | .stable => 0
  | .heap n => n + 1

/-- A larger advertised bound can be used to hide a smaller effect. -/
def covers (q p : HeapEffect) := p.rank ≤ q.rank

instance (q p : HeapEffect) : Decidable (q.covers p) :=
  inferInstanceAs (Decidable (p.rank ≤ q.rank))

def join (p q : HeapEffect) := if q.covers p then q else p

/-- A heap object can outlive a frame below it. Reserve the intervening
stack space only when the peak may grow. -/
def external (q : HeapEffect) (stack : Nat) :=
  if q.units = 0 then q else heap (stack + q.units)

def spend (n : Nat) (q : HeapEffect) := heap (n + q.units)

theorem spend_units (n : Nat) (q : HeapEffect) : (q.spend n).units = n + q.units := rfl

variable {p q r : HeapEffect}

theorem refl (p : HeapEffect) : p.covers p := Nat.le_refl _

theorem covers.trans (a : p.covers q) (b : q.covers r) : p.covers r := Nat.le_trans b a

theorem covers.units_le (a : p.covers q) : q.units ≤ p.units := by
  cases p <;> cases q <;> simp [covers,rank,units] at *
  assumption

theorem covers.stable (a : HeapEffect.stable.covers q) : q = .stable := by
  cases q <;> simp [covers,rank] at *

theorem join_left (p q : HeapEffect) : (join p q).covers p := by
  unfold join
  split
  · assumption
  · exact refl _

theorem join_right (p q : HeapEffect) : (join p q).covers q := by
  unfold join
  split
  · exact refl _
  · exact Nat.le_of_not_ge (by assumption)

theorem external_covers (q : HeapEffect) (n : Nat) : (q.external n).covers q := by
  unfold external
  split
  · exact refl _
  · cases q <;> simp [units,rank,covers]

theorem external_cost (q : HeapEffect) (n : Nat) (pos : 0 < q.units) :
    (q.external n).units = n + q.units := by
  rw [external,ite_eq_right (Nat.ne_of_gt pos)]
  rfl

end HeapEffect
end Svr.Spec
