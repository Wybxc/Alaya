import Svr.Validation.Borrow.Pointer

namespace Svr.Borrow
open Authority

abbrev Provider := Layout → State → Except Fault State

/-- Existential packaging hides the chosen field. A client can only rely
on the view guaranteed by the callee. -/
def Provides (run : Provider) (spec : Svr.Spec.Contract Pair View) : Prop :=
  ∀ l k p, spec.pre p →
    Triple (init k p) (run l (init k p))
      fun s => ∃ i, s = loan k p i ∧ spec.post p (view s i)

theorem Provides.callable {run : Provider} {spec : Svr.Spec.Contract Pair View}
    (h : Provides run spec) : spec.Valid := by
  intro p hp
  obtain ⟨s, _, _, i, _, post⟩ := (h ⟨.left⟩ ⟨0, 0⟩ p hp).sound
  exact ⟨view s i, post⟩

namespace Selector

inductive Cmp where
  | gt | ge | lt
  deriving Repr

def Cmp.test (op : Cmp) (p : Pair) : Bool :=
  match op with
  | .gt => decide (p.1 > p.2)
  | .ge => decide (p.1 ≥ p.2)
  | .lt => decide (p.1 < p.2)

def Cmp.rust : Cmp → String
  | .gt => ">"
  | .ge => ">="
  | .lt => "<"

inductive Program where
  | direct (field : Side)
  | branch (raw : Bool) (cmp : Cmp) (yes no : Side)
  deriving Repr

def select (p : Pair) : Program → Side
  | .direct i => i
  | .branch _ cmp yes no => if cmp.test p then yes else no

def run (code : Program) : Provider := fun l s =>
  if s.phase = .parent then
    let i := select s.mem code
    match code with
    | .branch true .. => rawBorrow l s i
    | _ => borrowField s i
  else .error .unauthorized

private def field : Side → String
  | .left => "p.0"
  | .right => "p.1"

def render : Program → String
  | .direct i => "pub fn first(p: &mut (i32, i32)) -> &mut i32 {\n    &mut " ++ field i ++ "\n}\n"
  | .branch raw cmp yes no =>
    let guard := "if p.0 " ++ cmp.rust ++ " p.1"
    "pub fn larger_mut(p: &mut (i32, i32)) -> &mut i32 {\n    " ++
    (if raw then
      "let chosen = " ++ guard ++ " {\n        &raw mut " ++ field yes ++
      "\n    } else {\n        &raw mut " ++ field no ++ "\n    };\n" ++
      "    // SAFETY: chosen projects a live field of the unique input borrow.\n" ++
      "    // The parent remains inaccessible while the returned borrow lives.\n" ++
      "    unsafe { &mut *chosen }"
    else guard ++ " { &mut " ++ field yes ++ " } else { &mut " ++ field no ++ " }") ++ "\n}\n"

theorem returns (code : Program) (l : Layout) (k : Region) (p : Pair) :
    run code l (init k p) = .ok (loan k p (select p code)) := by
  cases code with
  | direct => rfl
  | branch raw cmp yes no =>
    cases raw <;> simp [run, projected, init, loan, borrowField]

theorem provides_iff (code : Program) (spec : Svr.Spec.Contract Pair View) :
    Provides (run code) spec ↔
      ∀ k p, spec.pre p → spec.post p (view (loan k p (select p code)) (select p code)) := by
  constructor
  · intro h k p hp
    obtain ⟨s, ok, _, i, rfl, post⟩ := (h ⟨.left⟩ k p hp).sound
    rw [returns] at ok
    have heq := congrArg State.phase (Except.ok.inj ok)
    change LifetimeLogic.Phase.field (select p code) .primary = LifetimeLogic.Phase.field i .primary at heq
    cases heq
    exact post
  · intro h l k p hp
    exact Triple.intro (returns code l k p) rfl ⟨_, rfl, h k p hp⟩

theorem provides_larger (code : Program) :
    Provides (run code) larger ↔ ∀ p, valid p → get p (select p code) = maximum p := by
  rw [provides_iff]
  exact ⟨fun h p hp => (h ⟨0,0⟩ p hp).1,
    fun h k p hp => ⟨h p hp, _, field_verified hp⟩⟩

def firstCode := Program.direct .left
def firstSource := include_str "../../../examples/borrowing/src/first.rs"

theorem first_linked : render firstCode = firstSource := by decide +kernel

theorem first_correct : Provides (run firstCode) first :=
  (provides_iff _ _).mpr fun _ _ h => field_verified h

theorem wrong_first : ¬ Provides (run (.direct .right)) first := by
  intro h
  have bad := ((provides_iff _ _).mp h ⟨0,0⟩ (1,2) (by simp [first, valid, word])).1
  exact (by decide : (2 : Int) ≠ 1) bad

def lesser := Program.branch false .lt .left .right

theorem wrong_max : ¬ Provides (run lesser) larger := by
  intro h
  have bad := (provides_larger _).mp h (1,2) (by simp [valid, word])
  exact (by decide : (1 : Int) ≠ 2) bad

run_meta Alaya.Language.audit [``Provides.callable, ``returns, ``provides_iff, ``provides_larger,
  ``first_linked, ``first_correct, ``wrong_first, ``wrong_max]

end Selector
end Svr.Borrow
