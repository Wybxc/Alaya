import Lean.ToExpr

/-! Space and allocation history have different lifetimes. A retired
block no longer contributes to the high address but its identity cannot
be reused. An unknown history still allows an arbitrary number of calls
when their continuation needs no new identities. -/
namespace Svr.Spec

/-- Zero rank preserves the live map. Rank `n+1` allows retirement and
bounds heap growth by `n`. History, when known, bounds all new identities,
including temporary stack objects and already retired blocks. -/
structure HeapEffect where
  rank : Nat
  history : Option Nat
  deriving Repr, Inhabited, DecidableEq, Lean.ToExpr

namespace HeapEffect

def stable : HeapEffect := ⟨0,none⟩
def empty : HeapEffect := ⟨0,some 0⟩
def heap (n : Nat) : HeapEffect := ⟨n+1,none⟩

def units (p : HeapEffect) := p.rank - 1
def known (p : HeapEffect) := p.history.isSome
def count (p : HeapEffect) := p.history.getD 0

/-- Dropping a history bound always weakens a guarantee. -/
def covers (q p : HeapEffect) :=
  p.rank ≤ q.rank ∧ (q.known → p.known ∧ p.count ≤ q.count)

instance (q p : HeapEffect) : Decidable (q.covers p) :=
  inferInstanceAs (Decidable (_ ∧ (_ → _ ∧ _)))

private def combine (f : Nat → Nat → Nat) (p q : HeapEffect) : Option Nat :=
  if p.known && q.known then some (f p.count q.count) else none

def join (p q : HeapEffect) : HeapEffect :=
  ⟨max p.rank q.rank,combine max p q⟩

/-- If a future allocation needs a fresh identity, charge for every
identity the child could have used. No extra growth is charged for
retired frames when the continuation only reads, writes or releases. -/
def prefixCost (p q : HeapEffect) : Nat :=
  if q.units = 0 then p.units else max p.units p.count

def permits (p q : HeapEffect) := q.units == 0 || p.known

def sequence (p q : HeapEffect) : HeapEffect :=
  ⟨if q.units = 0 then max p.rank q.rank else p.prefixCost q + q.units + 1,
    combine (· + ·) p q⟩

/-- Only growth above a temporary frame needs to charge for that gap.
Every stack object still contributes to the identity count. -/
def external (q : HeapEffect) (stack : Nat) : HeapEffect :=
  ⟨if q.units = 0 then q.rank else stack + q.rank,q.history.map (stack + ·)⟩

def spend (n : Nat) (q : HeapEffect) : HeapEffect :=
  ⟨n + q.units + 1,q.history.map (n + ·)⟩

@[simp] theorem spend_units (n : Nat) (q : HeapEffect) : (q.spend n).units = n + q.units := rfl

variable {p q r : HeapEffect}

theorem refl (p : HeapEffect) : p.covers p := ⟨Nat.le_refl _,fun h => ⟨h,Nat.le_refl _⟩⟩

theorem spend_mono {m n : Nat} (q : HeapEffect) (le : m ≤ n) : (q.spend n).covers (q.spend m) := by
  cases e : q.history <;> simp [covers,spend,known,count,e] <;> omega

theorem covers.trans (a : p.covers q) (b : q.covers r) : p.covers r := by
  refine ⟨Nat.le_trans b.1 a.1,fun known => ?_⟩
  obtain ⟨k,first⟩ := a.2 known
  obtain ⟨z,second⟩ := b.2 k
  exact ⟨z,Nat.le_trans second first⟩

theorem covers.units_le (a : p.covers q) : q.units ≤ p.units := Nat.sub_le_sub_right a.1 _

theorem covers.stable (a : p.covers q) (zero : p.rank = 0) : q.rank = 0 :=
  Nat.eq_zero_of_le_zero (zero ▸ a.1 : q.rank ≤ 0)

@[simp] theorem join_empty (p : HeapEffect) : p.join empty = p := by
  rcases p with ⟨r,_|n⟩ <;> simp [join,empty,combine,known,count]

theorem join_left (p q : HeapEffect) : (join p q).covers p := by
  refine ⟨Nat.le_max_left ..,?_⟩
  cases a : p.history <;> cases b : q.history <;> simp [known,count,join,combine,a,b] <;> omega

theorem join_right (p q : HeapEffect) : (join p q).covers q := by
  refine ⟨Nat.le_max_right ..,?_⟩
  cases a : p.history <;> cases b : q.history <;> simp [known,count,join,combine,a,b] <;> omega

theorem external_history (q : HeapEffect) (n : Nat) (k : (q.external n).known) :
    q.known ∧ (q.external n).count = n + q.count := by
  cases e : q.history <;> simp [external,known,count,e] at *

theorem spend_history (n : Nat) (q : HeapEffect) (k : (q.spend n).known) :
    q.known ∧ (q.spend n).count = n + q.count := by
  cases e : q.history <;> simp [spend,known,count,e] at *

theorem release_covers (q : HeapEffect) : (q.spend 0).covers q := by
  constructor
  · simp only [spend,units]; omega
  · intro k
    obtain ⟨a,b⟩ := spend_history _ _ k
    exact ⟨a,by omega⟩

theorem external_covers (q : HeapEffect) (n : Nat) : (q.external n).covers q := by
  constructor
  · simp only [external]; split <;> omega
  · intro k
    obtain ⟨a,b⟩ := external_history _ _ k
    exact ⟨a,by omega⟩

theorem external_cost (q : HeapEffect) (n : Nat) (pos : 0 < q.units) :
    (q.external n).units = n + q.units := by
  change (if q.units = 0 then q.rank else n + q.rank) - 1 = _
  rw [ite_eq_right (Nat.ne_of_gt pos)]
  unfold units at *
  omega

theorem sequence_units (p q : HeapEffect) :
    (p.sequence q).units = p.prefixCost q + q.units := by
  change (if q.units = 0 then max p.rank q.rank else p.prefixCost q + q.units + 1) - 1 = _
  split
  · rename_i z
    rw [prefixCost,ite_eq_left z]
    unfold units at *
    omega
  · rfl

theorem prefix_left (p q : HeapEffect) : p.units ≤ p.prefixCost q := by
  unfold prefixCost; split <;> omega

theorem sequence_history (p q : HeapEffect) (k : (p.sequence q).known) :
    p.known ∧ q.known ∧ (p.sequence q).count = p.count + q.count := by
  cases a : p.history <;> cases b : q.history <;> simp [known,count,sequence,combine,a,b] at *

theorem sequence_left (p q : HeapEffect) : (p.sequence q).covers p := by
  constructor
  · have := prefix_left p q
    simp only [sequence]
    unfold units at *
    split <;> omega
  · intro k
    obtain ⟨a,_,c⟩ := sequence_history _ _ k
    exact ⟨a,by omega⟩

theorem sequence_right (p q : HeapEffect) : (p.sequence q).covers q := by
  constructor
  · simp only [sequence]
    split <;> unfold units at * <;> omega
  · intro k
    obtain ⟨_,a,c⟩ := sequence_history _ _ k
    exact ⟨a,by omega⟩

end HeapEffect
end Svr.Spec
