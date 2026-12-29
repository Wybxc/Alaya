import Svr.Validation.Limits.Client

namespace Svr.Limits.Implementation
open Client Lean

inductive Test where
  | gt | le
  deriving Repr, DecidableEq, ToExpr

inductive Value where
  | a | b
  deriving Repr, DecidableEq, ToExpr

structure Program where
  test : Test
  yes : Value
  no : Value
  deriving Repr, DecidableEq, ToExpr

def Value.read (a b : Int) : Value → Int
  | .a => a | .b => b

def Value.print : Value → String
  | .a => "a" | .b => "b"

def run (p : Program) (a b : Int) : Int :=
  let cond := match p.test with
    | .gt => decide (a > b)
    | .le => decide (a ≤ b)
  Value.read a b (if cond then p.yes else p.no)

def render (p : Program) : String :=
  let op := match p.test with
    | .gt => " > " | .le => " <= "
  "pub fn maximum(a: i32, b: i32) -> i32 {\n    if a" ++ op ++
    "b { " ++ p.yes.print ++ " } else { " ++ p.no.print ++ " }\n}\n"

def root : String :=
  "#![forbid(unsafe_code)]\n\nmod implementation;\npub use implementation::maximum;\n\n" ++
  "#[cfg(feature = \"proofs\")]\npub mod verification;\n"

def parse (src : String) : Except String Program := do
  for test in [Test.gt, .le] do
    for yes in [Value.a, .b] do
      for no in [Value.a, .b] do
        let p := Program.mk test yes no
        if render p == src then return p
  throw "source: unsupported implementation"

/-- The two test points determine the arm choices in this grammar. -/
def accepts (p : Program) : Bool := run p 1 2 == 2 && run p 2 1 == 2

theorem selected (p : Program) (ok : accepts p = true) (a b : Int) :
    run p a b = max a b := by
  rcases p with ⟨cmp, yes, no⟩
  cases cmp <;> cases yes <;> cases no <;> first | contradiction | skip
  all_goals
    by_cases h : a ≤ b
    · simp [run, Value.read, h, Int.not_lt.mpr h, Int.max_eq_right h]
    · have lt := Int.lt_of_not_ge h
      simp [run, Value.read, h, lt, Int.max_eq_left (Int.le_of_lt lt)]

theorem implements (v : Revision) (p : Program) (ok : accepts p = true) :
    Implements v (run p) := by
  intro a b
  rw [selected p ok]
  have bounds : cap a b (max a b) := ⟨Int.le_max_left _ _, Int.le_max_right _ _⟩
  have which : max a b = a ∨ max a b = b :=
    (Int.le_total a b).elim (fun h => .inr (Int.max_eq_right h)) (fun h => .inl (Int.max_eq_left h))
  constructor
  · cases v with
    | bounds => exact bounds
    | exact => exact ⟨which, bounds⟩
  · intro ha hb
    rcases which with h | h <;> rwa [h]

def Linked (v : Revision) (file crate : String) (p : Program) : Prop :=
  render p = file ∧ root = crate ∧ Implements v (run p)

theorem correct (v : Revision) (file crate : String) (p : Program) (ok : accepts p = true)
    (body : render p = file) (dispatch : root = crate) : Linked v file crate p :=
  ⟨body, dispatch, implements v p ok⟩

theorem rejected (v : Revision) (p : Program) (bad : accepts p = false) :
    ¬ Implements v (run p) := by
  intro h
  have x : cap 1 2 (run p 1 2) := by
    cases v
    · exact (h _ _).1
    · exact (h _ _).1.2
  have y : cap 2 1 (run p 2 1) := by
    cases v
    · exact (h _ _).1
    · exact (h _ _).1.2
  have a : (2 : Int) ≤ run p 1 2 := x.2
  have b : (2 : Int) ≤ run p 2 1 := y.1
  rcases p with ⟨cmp, yes, no⟩
  cases cmp <;> cases yes <;> cases no <;>
    simp [accepts, run, Value.read] at bad a b

run_meta Alaya.Language.audit [``selected, ``implements, ``correct, ``rejected]

end Svr.Limits.Implementation
