import Svr.Borrow.Commands

/-! A scoped return must restore the exact suspended stack. A fresh
serial on a different stack is insufficient, even for the same field. -/
namespace Svr.Borrow

inductive Above (base : Frames) : Frames → Prop where
  | here : Above base base
  | push {f} (n : Nat) (h : Above base f) : Above base (.nested n f)

namespace Above
variable {base f : Frames} {s t : State} {i : Side}

theorem le {done b} (h : Above base f) (openFrames : f.Open done b) :
    base.top ≤ f.top := by
  induction h generalizing b with
  | here => exact Nat.le_refl _
  | @push f n _ ih =>
    have lower : f.Open done n := openFrames.2.2
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih lower) lower.below)

theorem top_unique {done b} (h : Above base f) (openFrames : f.Open done b)
    (eq : base.top = f.top) : base = f := by
  cases h with
  | here => rfl
  | @push f n prior =>
    have lower : f.Open done n := openFrames.2.2
    exact False.elim ((Nat.ne_of_lt (Nat.lt_of_le_of_lt (prior.le lower) lower.below)) eq)

/-- The stack may grow and shrink arbitrarily while the child is live.
Popping the child leaves a permanent record at its original serial. -/
theorem pending (live : s.phase = .field i base) (path : Future s t)
    (unresolved : t.resolved base.top = none) :
    ∃ f, t.phase = .field i f ∧ Above base f := by
  induction path with
  | now => exact ⟨_, live, .here⟩
  | @later t u prior γ a ok ih =>
    unfold step at ok
    cases mode : t.phase with
    | parent | sealed => simp [mode] at ok
    | field j stack =>
      simp only [mode] at ok
      split at ok
      · cases a with
        | write z =>
          simp only [act] at ok
          split at ok
          · cases ok
            obtain ⟨f, h, above⟩ := ih unresolved
            exact ⟨f, h, above⟩
          · contradiction
        | reborrow =>
          cases ok
          obtain ⟨f, h, above⟩ := ih unresolved
          cases mode.symm.trans h
          exact ⟨_, rfl, .push _ above⟩
        | release =>
          cases ok
          simp only [record] at unresolved
          split at unresolved
          · contradiction
          · rename_i different
            obtain ⟨f, h, above⟩ := ih unresolved
            cases mode.symm.trans h
            cases above with
            | here => exact False.elim (different rfl)
            | push _ prev => exact ⟨_, rfl, prev⟩
      · contradiction

end Above

variable {k : Region} {p : Pair} {i : Side} {s t : State}

/-- An already returned serial cannot authorize an operation, even after
further nested scopes and writes to the same physical location. -/
theorem cannot_reopen {n : Nat} {z : Int} (inv : Tracks k p i s)
    (ended : s.resolved n = some z) (a : Action) (u : State) :
    step s (.field k n) a ≠ .ok u := by
  intro ok
  have life := inv.lifecycle
  unfold step at ok
  cases live : s.phase with
  | parent | sealed => simp [live] at ok
  | field j f =>
    simp only [Lifecycle, live] at life
    simp only [live, inv.identity, Name.field.injEq, true_and] at ok
    split at ok
    · rename_i eq
      rw [eq, life.2.pending] at ended
      contradiction
    · contradiction

namespace Commands
open Execution
variable {A : Type} {body : Name → Effect A} {f : Frames} {K : A → State → Prop}

theorem execute_scope {γ : Name} {u w : State} {v : A}
    (start : step s γ .reborrow = .ok t)
    (inside : (body (child s)).run t = .ok (v,u))
    (finish : step u (child s) .release = .ok w) :
    (scopedLoan γ body).run s = .ok (v,w) := by
  simp only [scopedLoan, run_reborrow, run_perform, Effect.bind, start, Except.map, Bind.bind, Except.bind, inside, finish, Effect.pure]

/-- The final value of the child is fixed at its own release. The parent
becomes active with precisely its original stack, and is still unresolved. -/
theorem restored (inv : Tracks k p i s) (live : s.phase = .field i f)
    (h : Effect.checks (scopedLoan (.field k f.top) body) s K) :
    ∃ v w, (scopedLoan (.field k f.top) body).run s = .ok (v,w) ∧ K v w ∧
      Tracks k p i w ∧ w.phase = .field i f ∧ w.resolved f.top = none ∧
      ∀ u, Future w u → readFinal u (child s) = .ok (.scalar (get w.mem i)) ∧
        ∀ a t, step u (child s) a ≠ .ok t := by
  obtain ⟨t,start,inside⟩ := (checks_scope _ _ _ _).mp h
  have invt := inv.preserved start
  have opened : t.phase = .field i (.nested s.next f) := by
    simp [step, inv.identity, live, act] at start
    rw [← start]
  obtain ⟨v,u,ok,move,w,finish,post⟩ := Effect.sound inside
  have invu := move.preserves invt
  have future := (move.after_projection (by simp [opened])).1
  have invw := invu.preserved finish
  refine ⟨v,w,execute_scope start ok finish, post, invw, ?_⟩
  unfold step at finish
  cases current : u.phase with
  | parent | sealed => simp [current] at finish
  | field j stack =>
    have life := invu.lifecycle
    simp only [Lifecycle, current] at life
    simp only [current, child, inv.identity, invu.identity, Name.field.injEq, true_and] at finish
    split at finish
    · rename_i eq
      have pending : u.resolved (Frames.nested s.next f).top = none := eq.symm ▸ life.2.pending
      obtain ⟨_,mode,above⟩ := Above.pending opened future pending
      cases current.symm.trans mode
      have exactStack := above.top_unique life.2 eq
      subst stack
      cases finish
      have original := invw.lifecycle
      simp only [Lifecycle] at original
      refine ⟨rfl, original.2.pending, ?_⟩
      intro a path
      have returned := completed_stable invw (n := s.next) (z := get u.mem i)
        (by simp [record, Frames.top]) path
      have inva := invw.future path
      simp only [readFinal, child, inv.identity, valuation, inva.identity, ↓reduceIte,
        returned, Option.map_some]
      exact ⟨trivial, cannot_reopen inva returned⟩
    · contradiction

run_meta Alaya.Language.audit [``Above.pending, ``Above.top_unique, ``cannot_reopen, ``execute_scope,
  ``restored]

end Commands
end Svr.Borrow
