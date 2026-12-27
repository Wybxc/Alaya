import Alaya.Program.Contract
import Alaya.Language.Audit

/-! Public, relational interface. No pointer representation or implementation
module is available here. An escape chooses one field once, before its caller
decides the eventual contents of the returned reference. -/
namespace Svr.Borrow

abbrev Pair := Int × Int
def word (n : Int) : Prop := -2147483648 ≤ n ∧ n ≤ 2147483647
def valid (p : Pair) : Prop := word p.1 ∧ word p.2
def maximum (p : Pair) := max p.1 p.2

inductive Side where
  | left | right
  deriving DecidableEq, Repr, BEq

def get (p : Pair) : Side → Int
  | .left => p.1
  | .right => p.2

def Final (p : Pair) (i : Side) (z : Int) (q : Pair) : Prop :=
  match i with
  | .left => q.1 = z ∧ q.2 = p.2
  | .right => q.1 = p.1 ∧ q.2 = z

structure View where
  entry : Int
  ends : Int → Pair → Prop

/-- Support all representable writes, not just those made by a chosen client. -/
def Field (p : Pair) (i : Side) (r : View) : Prop :=
  r.entry = get p i ∧ (∀ z, word z → ∃ q, r.ends z q) ∧
    ∀ z q, r.ends z q → word z ∧ valid q ∧ Final p i z q

def first : Alaya.Program.Contract Pair View where
  pre := valid
  post p r := Field p .left r

def larger : Alaya.Program.Contract Pair View where
  pre := valid
  post p r := r.entry = maximum p ∧ ∃ i, Field p i r

def increase : Alaya.Program.Contract Pair Pair where
  pre p := valid p ∧ maximum p < 2147483647
  post p q := valid q ∧ maximum q = maximum p + 1

theorem first_spec {p : Pair} {r : View} (h : first.post p r) :
    r.entry = p.1 ∧ ∀ z q, r.ends z q → q.1 = z ∧ q.2 = p.2 :=
  ⟨h.1, fun z q e => (h.2.2 z q e).2.2⟩

run_meta Alaya.Language.audit [``first_spec]

end Svr.Borrow
