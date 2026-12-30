import Svr.Semantics.Step

namespace Svr.Semantics

inductive Result where
  | timeout
  | fault
  | returned (output : Values)
  deriving DecidableEq, Repr

/-- The observable result and the actual final heap, including changes
to dynamic resources outside all activation records. -/
def runHeap (fuel : Nat) (m : Machine) : Result × Radium.Heap :=
  match m.config with
  | .returning r [] => (.returned r.observation,m.heap)
  | _ =>
    match fuel with
    | 0 => (.timeout,m.heap)
    | n + 1 =>
      match step m with
      | none => (.fault,m.heap)
      | some (_, d) => runHeap n d

def run (fuel : Nat) (m : Machine) : Result := (runHeap fuel m).1

/-- Execute from explicit addresses. The calling convention places fixed
owners first, followed by the data pointers of slice parameters. -/
def Image.runIn (image : Image) (fuel : Nat) (heap : Radium.Heap) (lent : Fields) (s : Values) :=
  match start image heap lent s with
  | some m => runHeap fuel m
  | none => (Result.fault,heap)

structure Owners where
  fields : Fields
  heap : Radium.Heap
  deriving DecidableEq, Repr

def ownInputs (abi : Rust.Signature) (s : Values) : Option Owners := do
  guard (s.data.length = abi.inputs.length)
  let (owners,h) ← reserveObjects .empty abi.owners
  let t ← storeFields h owners (abi.tail.map s.get)
  return ⟨owners,t⟩

def Image.launch (image : Image) (s : Values) : Option Machine := do
  let o ← ownInputs image.body.cfg.signature s
  start image o.heap o.fields s

def Image.run (image : Image) (fuel : Nat) (s : Values) :=
  match image.launch s with
  | some m => Semantics.run fuel m
  | none => Result.fault

/-- A finite path must reach the specified machine, including the heap. -/
inductive Path : Machine → Machine → Prop where
  | refl (c) : Path c c
  | cons {c d t events} : Step c events d → Path d t → Path c t

theorem Path.trans {c d t : Machine} (p : Path c d) (q : Path d t) : Path c t := by
  induction p with
  | refl => exact q
  | cons h _ ih => exact .cons h (ih q)

theorem Path.progress {c t : Machine} (p : Path c t) (ne : c ≠ t) :
    (∃ es d, Step c es d) ∧ ∀ es d, Step c es d → Path d t := by
  cases p with
  | refl => exact (ne rfl).elim
  | cons h tail =>
    refine ⟨⟨_, _, h⟩, fun es d actual => ?_⟩
    exact (deterministic h actual).2 ▸ tail

theorem runHeap_step {c d : Machine} {es : Events} (h : Step c es d) (n : Nat) :
    runHeap (n+1) c = runHeap n d := by
  unfold Step at h
  obtain ⟨cfg,t⟩ := c
  cases cfg with
  | running => simp only [runHeap, h]
  | returning r stack =>
    cases stack with
    | nil => contradiction
    | cons => simp only [runHeap, h]

theorem run_step {c d : Machine} {es : Events} (h : Step c es d) (n : Nat) :
    run (n+1) c = run n d := congrArg Prod.fst (runHeap_step h n)

theorem Path.returnsHeap {c : Machine} {r : Output} {h : Radium.Heap} (p : Path c ⟨.returning r [],h⟩) :
    ∃ bound, ∀ fuel ≥ bound, runHeap fuel c = (.returned r.observation,h) := by
  generalize he : Machine.mk (.returning r []) h = t at p
  induction p with
  | refl => cases he; exact ⟨0, fun n _ => by cases n <;> rfl⟩
  | cons h _ ih =>
    obtain ⟨n, hn⟩ := ih he
    refine ⟨n+1, ?_⟩
    intro m hm
    cases m with
    | zero => omega
    | succ m => exact (runHeap_step h m).trans (hn m (by omega))

theorem Path.returns {c : Machine} {r : Output} {h : Radium.Heap} (p : Path c ⟨.returning r [],h⟩) :
    ∃ bound, ∀ fuel ≥ bound, run fuel c = .returned r.observation := by
  obtain ⟨n,ok⟩ := p.returnsHeap
  exact ⟨n,fun m le => congrArg Prod.fst (ok m le)⟩

def Runs (image : Image) (input output : Values) : Prop :=
  ∃ m h ptr, image.launch input = some m ∧ Path m ⟨.returning ⟨output,ptr⟩ [],h⟩

theorem Runs.returns {image : Image} {s r : Values} (ran : Runs image s r) :
    ∃ bound, ∀ fuel ≥ bound, image.run fuel s = .returned r := by
  obtain ⟨m,_,_,start,trace⟩ := ran
  simpa only [Image.run,start] using trace.returns

theorem Runs.unique {image : Image} {s r t : Values} (first : Runs image s r)
    (second : Runs image s t) : r = t := by
  obtain ⟨m, hm⟩ := first.returns
  obtain ⟨n, hn⟩ := second.returns
  exact Result.returned.inj ((hm (max m n) (Nat.le_max_left ..)).symm.trans
    (hn (max m n) (Nat.le_max_right ..)))

end Svr.Semantics
