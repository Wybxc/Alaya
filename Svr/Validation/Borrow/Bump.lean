import Svr.Validation.Borrow.Blocks

/-! Two guarded writes through different borrow names. The Rust result
must expose the first value, even when the parent then changes memory. -/
namespace Svr.Borrow.Bump
open Svr.Validation.Resource Commands Blocks

def guarded (name : String) (op := Test.lt) (inc := 1) : Stmt :=
  .guard (.deref name) op (.var "limit") (.add name inc)

def routine (first second : Stmt) (result : Expr) : Block :=
  .scope "intermediate" "nested" "primary"
    (.statement first (.result (.deref "nested")))
    (.statement second (.result result))

def code := routine (guarded "nested") (guarded "primary") (.var "intermediate")
def source := include_str "../../../examples/borrowing/src/scoped.rs"
theorem linked : render code = source := by decide +kernel

def bump (limit x : Int) := if x < limit then x + 1 else x

def spec (limit : Int) : Svr.Spec.Contract Pair (Int × Pair) where
  pre p := valid p ∧ word limit
  post p r :=
    let m := bump limit (maximum p)
    let z := bump limit m
    r.1 = m ∧ word r.1 ∧ valid r.2 ∧ maximum r.2 = z ∧
      ∃ i, get p i = maximum p ∧ Final p i z r.2

/-- Both separately resolved names, in addition to the observable
contract. No equality of the child's final value to the parent's is assumed. -/
def Done (k : Region) (p : Pair) (limit v : Int) (s : State) :=
  s.region = k ∧ s.phase = .sealed ∧ (spec limit).post p (v,s.mem) ∧
    readFinal s (.field k 1) = .ok (.scalar v) ∧
    readFinal s (.field k 0) = .ok (.scalar (maximum s.mem)) ∧
    readFinal s (.pair k) = .ok (.pair s.mem)

def update (γ : Name) (limit : Int) : Effect Unit :=
  (load γ).bind fun x => (Effect.pure limit).bind fun y =>
    Effect.branch (x < y) ((load γ).bind fun z => perform γ (.write (z + (1 : Nat))))
      (Effect.pure ())

def body (γ : Name) (limit : Int) :=
  (scopedLoan γ fun δ => (update δ limit).bind fun _ => load δ).bind fun v =>
  (update γ limit).bind fun _ => Effect.pure v

/-- The intermediate result is the block's local integer. The second
test and store refer to the restored outer reference. -/
theorem elaborated (k : Region) (limit : Int) :
    code.eval (environment k limit) = body (.field k 0) limit := rfl

theorem range {x limit : Int} (hw : word x) (hl : word limit) :
    word (bump limit x) ∧ x ≤ bump limit x := by
  unfold bump word at *
  split <;> omega

theorem same (p : Pair) (i : Side) : store p i (get p i) = p := by
  cases i <;> rfl

theorem stored (p : Pair) (i : Side) (z : Int) : get (store p i z) i = z := by
  cases i <;> rfl

theorem overwrite (p : Pair) (i : Side) (x y : Int) : store (store p i x) i y = store p i y := by
  cases i <;> rfl

theorem checks_update {s : State} {i : Side} {f : Frames} {γ : Name} {limit : Int}
    (live : s.phase = .field i f) (current : γ = .field s.region f.top)
    (hw : word (get s.mem i)) (hl : word limit) (K : Unit → State → Prop) :
    Effect.checks (update γ limit) s K ↔
      K () {s with mem := store s.mem i (bump limit (get s.mem i))} := by
  have read : readCurrent s γ = .ok (get s.mem i) := by simp [readCurrent, live, current]
  simp only [update, Effect.checks_bind, checks_load, Effect.checks_pure,
    Effect.checks_branch, checks_perform, read, Except.ok.injEq, exists_eq_left']
  by_cases lt : get s.mem i < limit
  · have safe : word (get s.mem i + 1) := by simpa [bump, lt] using (range hw hl).1
    unfold word at safe
    simp [lt, step, act, live, current, safe, bump]
  · simp [lt, bump, same]

run_meta Alaya.Language.audit [``Blocks.no_out_of_scope, ``linked, ``elaborated, ``range, ``checks_update]

end Svr.Borrow.Bump
