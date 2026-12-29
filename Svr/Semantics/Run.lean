import Svr.Semantics.Step

namespace Svr.Semantics

/-- A fault is a non-value without a transition. A budget is a property
of this test runner alone and never an assumption of a correctness proof. -/
inductive Result where
  | timeout
  | fault
  | returned (output : Store)

def run (fuel : Nat) (c : Config) : Result :=
  match c with
  | .returning r [] => .returned r
  | _ =>
    match fuel with
    | 0 => .timeout
    | n + 1 =>
      match step c with
      | none => .fault
      | some (_, d) => run n d

def Image.run (image : Image) (fuel : Nat) (input : Store) :=
  Semantics.run fuel (start image input)

/-- The trace is finite and must reach its specified destination. -/
inductive Path : Config → Config → Prop where
  | refl (c) : Path c c
  | cons {c d t events} : Step c events d → Path d t → Path c t

theorem Path.trans {c d t : Config} (p : Path c d) (q : Path d t) : Path c t := by
  induction p with
  | refl => exact q
  | cons h _ ih => exact .cons h (ih q)

/-- All possible immediate successors follow this suffix. -/
theorem Path.progress {c t : Config} (p : Path c t) (ne : c ≠ t) :
    (∃ es d, Step c es d) ∧ ∀ es d, Step c es d → Path d t := by
  cases p with
  | refl => exact (ne rfl).elim
  | cons h tail =>
    refine ⟨⟨_, _, h⟩, fun es d actual => ?_⟩
    exact (deterministic h actual).2 ▸ tail

theorem run_step {c d : Config} {es : Events} (h : Step c es d) (n : Nat) :
    run (n+1) c = run n d := by
  unfold Step at h
  cases c with
  | running => simp only [run, h]
  | returning r stack =>
    cases stack with
    | nil => contradiction
    | cons => simp only [run, h]

theorem Path.returns {c : Config} {r : Store} (p : Path c (.returning r [])) :
    ∃ bound, ∀ fuel ≥ bound, run fuel c = .returned r := by
  generalize he : Config.returning r [] = t at p
  induction p with
  | refl => subst_vars; exact ⟨0, fun _ _ => by simp [run]⟩
  | cons h _ ih =>
    obtain ⟨n, hn⟩ := ih he
    refine ⟨n+1, ?_⟩
    intro m hm
    cases m with
    | zero => omega
    | succ m => exact (run_step h m).trans (hn m (by omega))

/-- The same result is delivered in every calling context. -/
def Runs (image : Image) (input output : Store) : Prop :=
  ∀ k, Path (start image input k) (.returning output k)

theorem Runs.unique {image : Image} {s r t : Store} (first : Runs image s r)
    (second : Runs image s t) : r = t := by
  obtain ⟨m, hm⟩ := (first []).returns
  obtain ⟨n, hn⟩ := (second []).returns
  exact Result.returned.inj ((hm (max m n) (Nat.le_max_left ..)).symm.trans
    (hn (max m n) (Nat.le_max_right ..)))

end Svr.Semantics
