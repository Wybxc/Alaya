import Svr.Borrow.Machine

namespace Svr.Borrow

/-- Every live frame is unresolved and bears a fresh name above its parent. -/
def Frames.Open (done : Nat → Option Int) (bound : Nat) : Frames → Prop
  | .primary => 0 < bound ∧ done 0 = none
  | .nested n parent => n < bound ∧ done n = none ∧ parent.Open done n

namespace Frames.Open
variable {done : Nat → Option Int} {f : Frames} {b c : Nat}

theorem weaken (h : f.Open done b) (le : b ≤ c) : f.Open done c := by
  cases f <;> exact ⟨Nat.lt_of_lt_of_le h.1 le, h.2⟩

theorem below (h : f.Open done b) : f.top < b := by
  cases f <;> exact h.1

theorem pending (h : f.Open done b) : done f.top = none := by
  cases f with
  | primary => exact h.2
  | nested => exact h.2.1

theorem primary_pending (h : f.Open done b) : done 0 = none := by
  induction f generalizing b with
  | primary => exact h.2
  | nested _ _ ih => exact ih h.2.2

theorem fresh_record (h : f.Open done b) (le : b ≤ c) (z : Int) :
    f.Open (record done c z) b := by
  induction f generalizing b with
  | primary =>
    have pos := h.1
    exact ⟨pos, by rw [record, ite_eq_right (by omega)]; exact h.2⟩
  | nested n parent ih =>
    have lt := h.1
    exact ⟨lt, by rw [record, ite_eq_right (by omega)]; exact h.2.1, ih h.2.2 (by omega)⟩

end Frames.Open

def Fresh (done : Nat → Option Int) (bound : Nat) : Prop := ∀ n, bound ≤ n → done n = none

def Lifecycle (s : State) (i : Side) : Prop :=
  match s.phase with
  | .parent => False
  | .field j stack => j = i ∧ stack.Open s.resolved s.next
  | .sealed => s.resolved 0 = some (get s.mem i)

structure Tracks (k : Region) (p : Pair) (i : Side) (s : State) : Prop where
  identity : s.region = k
  validMem : valid s.mem
  unchanged : Final p i (get s.mem i) s.mem
  fresh : Fresh s.resolved s.next
  lifecycle : Lifecycle s i

theorem begins (k : Region) (p : Pair) (i : Side) (h : valid p) : Tracks k p i (loan k p i) :=
  ⟨rfl, h, by cases i <;> exact ⟨rfl,rfl⟩, fun _ _ => rfl, rfl, Nat.zero_lt_succ _, rfl⟩

private theorem store_valid {p : Pair} {z : Int} (i : Side) (v : valid p) (w : word z) :
    valid (store p i z) := by
  cases i with
  | left => exact ⟨w, v.2⟩
  | right => exact ⟨v.1, w⟩

private theorem store_frame {p q : Pair} {i : Side} (z : Int)
    (h : Final p i (get q i) q) : Final p i (get (store q i z) i) (store q i z) := by
  cases i with
  | left => exact ⟨rfl, h.2⟩
  | right => exact ⟨h.1, rfl⟩

variable {k : Region} {p : Pair} {i : Side} {s t : State}

theorem Tracks.preserved (h : Tracks k p i s) {γ : Name} {a : Action}
    (ok : step s γ a = .ok t) : Tracks k p i t := by
  have live := h.lifecycle
  unfold Lifecycle at live
  unfold step at ok
  cases mode : s.phase with
  | parent | sealed => simp [mode] at ok
  | field j stack =>
    simp only [mode] at live ok
    obtain ⟨rfl, active⟩ := live
    split at ok
    · cases a with
      | write z =>
        simp only [act] at ok
        split at ok
        · rename_i bounds
          cases ok
          exact ⟨h.identity, store_valid j h.validMem bounds, store_frame z h.unchanged, h.fresh,
            by simp only [Lifecycle, mode]; exact ⟨trivial, active⟩⟩
        · contradiction
      | reborrow =>
        cases ok
        exact ⟨h.identity, h.validMem, h.unchanged,
          fun n le => h.fresh n (Nat.le_of_succ_le le),
          rfl, Nat.lt_succ_self _, h.fresh _ (Nat.le_refl _), active⟩
      | release =>
        cases ok
        refine ⟨h.identity, h.validMem, h.unchanged, ?_, ?_⟩
        · intro n le
          change s.next ≤ n at le
          have below := active.below
          exact (ite_eq_right (show n ≠ stack.top by omega)).trans (h.fresh n le)
        · cases stack with
          | primary => rfl
          | nested n rest =>
            have parent : rest.Open s.resolved n := active.2.2
            exact ⟨rfl, (parent.fresh_record (Nat.le_refl _) _).weaken (Nat.le_of_lt active.1)⟩
    · contradiction

theorem Tracks.future (h : Tracks k p i s) (steps : Future s t) : Tracks k p i t := by
  induction steps with
  | now => exact h
  | later _ _ _ ok ih => exact ih.preserved ok

theorem no_early_read (h : Tracks k p i s) {j : Side} {stack : Frames}
    (live : s.phase = .field j stack) :
    readFinal s (.pair k) = .error .unresolved ∧
    readFinal s (.field k 0) = .error .unresolved ∧
    readFinal s (.field k stack.top) = .error .unresolved := by
  have openFrames := h.lifecycle
  simp only [Lifecycle, live] at openFrames
  simp [readFinal, valuation, live, h.identity, openFrames.2.pending, openFrames.2.primary_pending]

run_meta Alaya.Language.audit [``begins, ``Tracks.preserved, ``Tracks.future, ``no_early_read]

end Svr.Borrow
