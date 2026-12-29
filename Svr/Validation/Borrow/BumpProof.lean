import Svr.Validation.Borrow.Bump

namespace Svr.Borrow.Bump
open Svr.Validation.Resource Commands Blocks
open scoped Noel.Logic

def opened (k : Region) (p : Pair) (i : Side) : State :=
  {loan k p i with phase := .field i (.nested 1 .primary), next := 2}

def resumed (k : Region) (p : Pair) (i : Side) (m : Int) : State :=
  {loan k p i with mem := store p i m, next := 2, resolved := record (fun _ => none) 1 m}

def finalState (k : Region) (p : Pair) (i : Side) (m z : Int) : State :=
  {resumed k p i m with
    phase := .sealed, mem := store p i z
    resolved := record (record (fun _ => none) 1 m) 0 z}

variable {k : Region} {p : Pair} {i : Side} {limit : Int}

theorem checks_child (hw : word (get p i)) (hl : word limit) (K : Int → State → Prop) :
    Effect.checks
      (scopedLoan (.field k 0) fun δ => (update δ limit).bind fun _ => load δ)
      (loan k p i) K ↔
    let m := bump limit (get p i)
    K m (resumed k p i m) := by
  have start : step (loan k p i) (.field k 0) .reborrow = .ok (opened k p i) := by
    simp [step, loan, init, LifetimeLogic.Frames.top, act, opened]
  rw [checks_scope, start]
  simp only [Except.ok.injEq, exists_eq_left', Effect.checks_bind]
  rw [checks_update (s := opened k p i) (γ := child (loan k p i)) (i := i) (f := .nested 1 .primary) rfl rfl hw hl]
  let m := bump limit (get p i)
  let middle := {opened k p i with mem := store p i m}
  have read : readCurrent middle (child (loan k p i)) = .ok m := by
    simp [middle, opened, child, loan, init, readCurrent, LifetimeLogic.Frames.top, stored]
  have finish : step middle (child (loan k p i)) .release = .ok (resumed k p i m) := by
    simp [middle, opened, child, loan, init, step, act, LifetimeLogic.Frames.top, stored, resumed]
  rw [checks_load]
  change (∃ z, readCurrent middle (child (loan k p i)) = .ok z ∧
    ∃ w, step middle (child (loan k p i)) .release = .ok w ∧ K z w) ↔ K m (resumed k p i m)
  rw [read]
  simp only [Except.ok.injEq, exists_eq_left', finish]

theorem checks_body (hw : word (get p i)) (hl : word limit) (K : Int → State → Prop) :
    Effect.checks (body (.field k 0) limit) (loan k p i) K ↔
    let m := bump limit (get p i)
    K m {resumed k p i m with mem := store p i (bump limit m)} := by
  rw [body, Effect.checks_bind, checks_child hw hl]
  let m := bump limit (get p i)
  have middle : get (resumed k p i m).mem i = m := stored _ _ _
  have safe : word (get (resumed k p i m).mem i) := middle.symm ▸ (range hw hl).1
  rw [Effect.checks_bind, checks_update (γ := .field k 0) (i := i) (f := .primary) rfl rfl safe hl,
    Effect.checks_pure]
  simp only [m, resumed, stored, overwrite]

theorem final_release (k : Region) (p : Pair) (i : Side) (m z : Int) :
    step {resumed k p i m with mem := store p i z} (.field k 0) .release =
      .ok (finalState k p i m z) := by
  simp [step, act, finalState, resumed, loan, init, LifetimeLogic.Frames.top, stored]

theorem post {m z : Int} (hp : valid p) (hl : word limit) (maximal : get p i = maximum p)
    (first : m = bump limit (get p i)) (second : z = bump limit m) :
    Done k p limit m (finalState k p i m z) := by
  have original : word (get p i) := by cases i <;> first | exact hp.1 | exact hp.2
  have mid : word m ∧ get p i ≤ m := first.symm ▸ range original hl
  have last : word z ∧ m ≤ z := second.symm ▸ range mid.1 hl
  have maxEq : maximum (store p i z) = z := by
    cases i <;> simp only [store, get, maximum] at * <;> omega
  have storedOK : valid (store p i z) := by
    cases i
    · exact ⟨last.1,hp.2⟩
    · exact ⟨hp.1,last.1⟩
  have final : Final p i z (store p i z) := by cases i <;> exact ⟨rfl,rfl⟩
  have conclusion : (spec limit).post p (m, store p i z) := by
    simp only [spec, ← maximal, ← first, ← second]
    exact ⟨trivial, mid.1, storedOK, maxEq, i, rfl, final⟩
  refine ⟨rfl, rfl, conclusion, ?_⟩
  simp [readFinal, valuation, finalState, resumed, loan, init, record, maxEq]

theorem checked {run : Provider} (h : Borrow.Provides run larger) (l : Layout)
    (k : Region) (pre : (spec limit).pre p) :
    Effect.checks (execute h l k p limit code) (init k p) (Done k p limit) := by
  obtain ⟨hp, hl⟩ := pre
  rw [execute, Effect.checks_bind, checks_select]
  refine ⟨hp, fun i choice => ?_⟩
  have hw : word (get p i) := by cases i <;> first | exact hp.1 | exact hp.2
  rw [elaborated, Effect.checks_bind, checks_body hw hl, Effect.checks_bind, checks_perform]
  refine ⟨_, final_release _ _ _ _ _, ?_⟩
  rw [Effect.checks_pure]
  exact post hp hl choice.1 rfl rfl

theorem framed {run : Provider} (h : Borrow.Provides run larger) (l : Layout)
    (k : Region) (pre : (spec limit).pre p) (F : Authority.Spatial) :
    Authority.own (init k p) ∗ₙ F ⊢ₙ
      Effect.spatial (execute h l k p limit code) (init k p)
        (fun x => Effect.delivered (init k p) (Done k p limit) x ∗ₙ F) :=
  Effect.frame (checked h l k pre) F

def Correct (run : Provider) : Prop :=
  render code = source ∧ ∀ l k p limit, (spec limit).pre p →
    ∃ z t, evaluate run l k p limit code = .ok (z,t) ∧
      Advances (init k p) t ∧ Done k p limit z t

theorem correct {run : Provider} (h : Borrow.Provides run larger) : Correct run := by
  refine ⟨linked, ?_⟩
  intro l k p limit pre
  rw [← projection h]
  exact Effect.sound (checked h l k pre)

run_meta Alaya.Language.audit [``Blocks.projection, ``checks_child, ``checks_body, ``post, ``checked, ``framed, ``correct]
#print axioms Svr.Borrow.Bump.correct

end Svr.Borrow.Bump
