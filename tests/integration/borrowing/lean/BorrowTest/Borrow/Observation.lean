import BorrowTest.Borrow.Invariant

namespace BorrowTest.Borrow

def resolvedAs (k : Region) (z : Int) (q : Pair) (π : Finals) : Prop :=
  π (.field k 0) = some (.scalar z) ∧ π (.pair k) = some (.pair q)

def result (k : Region) (p : Pair) (i : Side) (π : Finals) : Prop :=
  ∃ z q, resolvedAs k z q π ∧ word z ∧ valid q ∧ Final p i z q

/-- The public view of a live borrow is its entry value together with
a relation quantified over possible completions of this actual execution. -/
def view (s : State) (i : Side) : View where
  entry := get s.mem i
  ends z q := ∃ t, Future s t ∧ t.phase = .sealed ∧ resolvedAs s.region z q (valuation t)

variable {k : Region} {p : Pair} {i : Side} {s t : State}

theorem observed (h : Tracks k p i s) : Observation s (result k p i) := by
  intro t steps sealed
  have inv := h.future steps
  have done := inv.lifecycle
  simp only [Lifecycle, sealed] at done
  refine ⟨get t.mem i, t.mem, ?_, ?_, inv.validMem, inv.unchanged⟩
  · simp [resolvedAs, valuation, inv.identity, sealed, done]
  · cases i with
    | left => exact inv.validMem.1
    | right => exact inv.validMem.2

theorem unique_final {z z' : Int} {q q' : Pair} {π : Finals}
    (h : resolvedAs k z q π) (h' : resolvedAs k z' q' π) : z = z' ∧ q = q' := by
  have a := h.1.symm.trans h'.1
  have b := h.2.symm.trans h'.2
  simp only [Option.some.injEq, Snapshot.scalar.injEq, Snapshot.pair.injEq] at a b
  exact ⟨a, b⟩

theorem sealed_view (h : Tracks k p i s) {z : Int} {q : Pair} (ends : (view s i).ends z q) :
    word z ∧ valid q ∧ Final p i z q := by
  obtain ⟨t, steps, done, actual⟩ := ends
  rw [h.identity] at actual
  obtain ⟨z', q', predicted, conclusion⟩ := resolve ((observed h).mono steps) done
  obtain ⟨rfl, rfl⟩ := unique_final predicted actual
  exact conclusion

def written (k : Region) (p : Pair) (i : Side) (z : Int) :=
  {loan k p i with mem := store p i z}

def finished (k : Region) (p : Pair) (i : Side) (z : Int) : State :=
  {written k p i z with phase := .sealed, resolved := record (fun _ => none) 0 z}

theorem write_ok {z : Int} (h : word z) :
    step (loan k p i) (.field k 0) (.write z) = .ok (written k p i z) := by
  unfold word at h
  simp [step, act, loan, init, LifetimeLogic.Frames.top, h, written]

theorem finish_ok (z : Int) :
    step (written k p i z) (.field k 0) .release = .ok (finished k p i z) := by
  cases i <;> simp [step, act, loan, init, LifetimeLogic.Frames.top, written, finished, get, store]

theorem realizes {z : Int} (h : word z) : (view (loan k p i) i).ends z (store p i z) := by
  refine ⟨finished k p i z, .later (.later .now _ _ (write_ok h)) _ _ (finish_ok _), rfl, ?_⟩
  simp [resolvedAs, valuation, finished, written, loan, init, record]

theorem field_verified (h : valid p) : Field p i (view (loan k p i) i) :=
  ⟨rfl, fun _ hz => ⟨_, realizes hz⟩, fun _ _ => sealed_view (begins k p i h)⟩

theorem double_return {s : State} (done : s.phase = .sealed) (γ : Name) :
    step s γ .release = .error .alreadyReturned := by simp [step, done]

theorem sealed_stable (done : s.phase = .sealed) (future : Future s t) : t = s := by
  induction future with
  | now => rfl
  | later _ _ _ ok ih => simp [step, ih, done] at ok

/-- Even after an arbitrary number of nested reborrows, every live state
admits a legal sequence of returns. -/
theorem can_seal {f : Frames} (live : s.phase = .field i f) :
    ∃ u, Future s u ∧ u.phase = .sealed := by
  induction f generalizing s with
  | primary =>
    have ok : step s (.field s.region 0) .release = act s i .primary .release := by
      simp [step, live, LifetimeLogic.Frames.top]
    exact ⟨_, .later .now _ _ ok, rfl⟩
  | nested n parent ih =>
    have ok : step s (.field s.region n) .release =
        act s i (.nested n parent) .release := by simp [step, live, LifetimeLogic.Frames.top]
    let prev := {s with
      phase := LifetimeLogic.Phase.field i parent
      resolved := record s.resolved n (get s.mem i)}
    have returned : Future s prev := .later .now _ _ ok
    obtain ⟨u, rest, done⟩ := ih (s := prev) rfl
    exact ⟨u, returned.trans rest, done⟩

theorem completed_stable (inv : Tracks k p i s) {n : Nat} {z : Int}
    (resolved : s.resolved n = some z) (future : Future s t) : t.resolved n = some z := by
  induction future with
  | now => exact resolved
  | @later t u steps γ a ok ih =>
    have life := (inv.future steps).lifecycle
    unfold Lifecycle at life
    unfold step at ok
    cases mode : t.phase with
    | parent | sealed => simp [mode] at ok
    | field j stack =>
      simp only [mode] at life ok
      split at ok
      · cases a with
        | reborrow => cases ok; exact ih
        | write =>
          simp only [act] at ok
          split at ok
          · cases ok; exact ih
          · contradiction
        | release =>
          have ne : n ≠ stack.top := by
            intro eq
            rw [eq, life.2.pending] at ih
            contradiction
          cases ok
          exact (ite_eq_right ne).trans ih
      · contradiction

run_meta Alaya.Language.audit [``observed, ``sealed_view, ``field_verified, ``double_return,
  ``sealed_stable, ``can_seal, ``completed_stable]

end BorrowTest.Borrow
