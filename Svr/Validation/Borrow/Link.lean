import Svr.Validation.Borrow.Client
import Svr.Validation.Borrow.Selector

namespace Svr.Borrow.Client
open Authority
open scoped Noel.Logic

/-- Evaluate the load, checked increment, store and NLL return. -/
def body (program : Program) (k : Region) (s : State) : Except Fault State := do
  let γ := LifetimeLogic.Name.field k 0
  let n ← readCurrent s γ
  let changed ← step s γ (.write (n + program.increment))
  step changed γ .release

def execute (program : Program) (callee : Provider) (l : Layout) (k : Region) (p : Pair) :=
  callee l (init k p) >>= body program k

def Done (p : Pair) (s : State) := s.phase = .sealed ∧ increase.post p s.mem

private theorem entry (k : Region) (p : Pair) (i : Side) :
    readCurrent (loan k p i) (.field k 0) = .ok (get p i) := by
  simp [readCurrent, loan, init, LifetimeLogic.Frames.top]

private theorem after_call {k : Region} {p : Pair} {i : Side} (pre : increase.pre p)
    (spec : larger.post p (view (loan k p i) i)) :
    Triple (loan k p i) (body code k (loan k p i)) (Done p) := by
  let z := get p i + 1
  have proof := (verified.2 p pre).2 _ spec
  have safe : word z := proof.1
  have result : increase.post p (store p i z) := proof.2.2 _ (realizes safe)
  have write : Triple (loan k p i) (step (loan k p i) (.field k 0) (.write z))
      (fun s => s = written k p i z) := Triple.intro (write_ok safe) rfl rfl
  simp only [body, entry]
  apply write.bind (fun s => step s (.field k 0) .release)
  rintro _ rfl
  exact Triple.intro (finish_ok _) rfl ⟨rfl, result⟩

/-- A single link proof, independent of the caller's choice of provider. -/
theorem link {callee : Provider} (h : Provides callee larger)
    (l : Layout) (k : Region) (p : Pair) (pre : increase.pre p) :
    Triple (init k p) (execute code callee l k p) (Done p) := by
  apply (h l k p pre.1).bind (body code k)
  rintro _ ⟨i, rfl, spec⟩
  exact after_call pre spec

theorem with_frame {callee : Provider} (h : Provides callee larger)
    (l : Layout) (k : Region) (p : Pair) (pre : increase.pre p) (F : Spatial) :
    own (init k p) ∗ₙ F ⊢ₙ Authority.wp (init k p) (execute code callee l k p)
      (fun s => post (Done p) s ∗ₙ F) :=
  (link h l k p pre).frame F

def Correct (callee : Provider) : Prop :=
  render code = source ∧ ∀ l k p, increase.pre p →
    ∃ s, execute code callee l k p = .ok s ∧ s.region = k ∧ s.phase = .sealed ∧
      valid s.mem ∧ maximum s.mem = maximum p + 1

theorem correct {callee : Provider} (h : Provides callee larger) : Correct callee := by
  refine ⟨verified.1, fun l k p pre => ?_⟩
  obtain ⟨s, ok, same, closed, postcondition⟩ := (link h l k p pre).sound
  exact ⟨s, ok, same.symm, closed, postcondition⟩

theorem overflow {k : Region} {p : Pair} {i : Side} (hi : get p i = 2147483647) :
    body code k (loan k p i) = .error .overflow := by
  simp only [body, entry]
  rw [hi]
  simp [step, act, loan, init, LifetimeLogic.Frames.top, code, Bind.bind, Except.bind]

theorem lesser_counterexample :
    ∃ s, execute code (Selector.run Selector.lesser) ⟨.left⟩ ⟨0,0⟩ (1,2) = .ok s ∧
      maximum s.mem = 2 ∧ ¬ increase.post (1,2) s.mem :=
  ⟨finished ⟨0,0⟩ (1,2) .left 2, rfl, rfl, fun h => (by decide : (2 : Int) ≠ 3) h.2⟩

run_meta Alaya.Language.audit [``link, ``correct, ``with_frame, ``overflow, ``lesser_counterexample]

end Svr.Borrow.Client
