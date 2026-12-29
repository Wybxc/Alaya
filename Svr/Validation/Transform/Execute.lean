import Svr.Validation.Transform.Source
import Svr.Validation.Runtime.Refinement

namespace Svr.Substitution
open Alaya.Examples.Expressions Owned

/-- The derived Clone traverses the borrowed value. It never takes
a place from the owned store and it cannot call substitute. Box
identities are unobservable in this by-value fragment. -/
def cloneAt : Nat → Expr → Result Expr
  | 0, _ => .error .exhausted
  | n+1, .add a b => both Expr.add (cloneAt n a) (cloneAt n b)
  | n+1, .mul a b => both Expr.mul (cloneAt n a) (cloneAt n b)
  | _+1, e => .ok e

def perform (depth : Nat) (input value : Expr) : Action → Result Expr
  | .input => .ok input
  | .copy => cloneAt depth value

def compareIndex : Test → Nat → Nat → Bool
  | .eq, i, j => i == j
  | .ne, i, j => i != j

def execute (p : Program) (slot : Nat) (value : Expr) : Nat → Expr → Result Expr
  | 0, _ => .error .exhausted
  | n+1, input =>
    match input with
    | .add x y => exec (execute p slot value n) (boxes x y) p.add.body
    | .mul x y => exec (execute p slot value n) (boxes x y) p.mul.body
    | .var i => perform n input value (if compareIndex p.test i slot then p.hit else p.miss)
    | .const _ => perform n input value p.miss

structure Request where
  input : Expr
  slot : Nat
  value : Expr

def Runs (p : Program) (r : Request) (output : Expr) :=
  ∃ n, execute p r.slot r.value n r.input = .ok output

theorem same_branch (op : Bin) (a b : Expr) (f : Expr → Result Expr) :
    exec f (boxes a b) (.node op (.call (.unbox .lhs)) (.call (.unbox .rhs))) =
      both (match op with | .add => Expr.add | .mul => Expr.mul) (f a) (f b) := by
  simp [exec, load, take, boxes, both, Bind.bind, Except.bind, Pure.pure, Except.pure]
  cases f a <;> simp [put, boxes] <;> cases f b <;> rfl

theorem onAdd (k : Nat) (v a b : Expr) (n : Nat) :
    execute code k v (n+1) (.add a b) =
    both Expr.add (execute code k v n a) (execute code k v n b) :=
  same_branch .add a b _

theorem onMul (k : Nat) (v a b : Expr) (n : Nat) :
    execute code k v (n+1) (.mul a b) =
    both Expr.mul (execute code k v n a) (execute code k v n b) :=
  same_branch .mul a b _

/-- A malformed extractor cannot silently duplicate a moved child. -/
example (a b : Expr) :
    execute {code with add := {code.add with right := .unbox .lhs}} 0 b 2
      (.add (.const 1) a) = .error .invalidMove := rfl

end Svr.Substitution
