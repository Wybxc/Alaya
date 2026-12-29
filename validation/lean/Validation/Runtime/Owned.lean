import Lean
import Validation.Math.ExpressionModel

/-! By-value fragment. Each operand consumes a live local. Destructuring a
binary node transfers ownership of two disjoint boxes. Allocation is abstract
and no pointer identity can be observed. The fuel bounds active call depth. -/
namespace Svr.Owned
open Validation.Math.Expressions

/-- Value representation for 64-bit Rust. Arithmetic is confined to the spec. -/
def Valid : Expr → Prop
  | .const c => -(2^63 : Int) ≤ c ∧ c < (2^63 : Int)
  | .var i => i < 2^64
  | .add a b | .mul a b => Valid a ∧ Valid b

inductive Local where
  | arg | lhs | rhs
  deriving DecidableEq, Repr

inductive Bin where
  | add | mul
  deriving Repr

inductive Place where
  | local (x : Local)
  | unbox (x : Local)
  deriving Repr

inductive Value where
  | move (p : Place)
  | call (p : Place)
  | zero
  deriving Repr

inductive Body where
  | ret (v : Value)
  | node (op : Bin) (left right : Value)
  | bind (name : Local) (rhs : Value) (rest : Body)
  | matchZero (v : Value) (yes : Body) (name : Local) (other : Body)
  deriving Repr

structure Program where
  atom : Body
  add : Body
  mul : Body
  deriving Repr

inductive Stop where
  | exhausted
  | invalidMove
  deriving Repr, DecidableEq

abbrev Result := Except Stop

inductive Slot where
  | owned (v : Expr)
  | boxed (v : Expr)

abbrev Store := Local → Option Slot

def put (s : Store) (x : Local) (v : Option Slot) : Store :=
  fun y => if y = x then v else s y

def take (s : Store) : Place → Result (Expr × Store)
  | .local x =>
    match s x with
    | some (.owned a) => .ok (a, put s x none)
    | _ => .error .invalidMove
  | .unbox x =>
    match s x with
    | some (.boxed a) => .ok (a, put s x none)
    | _ => .error .invalidMove

def load (recall : Expr → Result Expr) (s : Store) : Value → Result (Expr × Store)
  | .move p => take s p
  | .zero => .ok (.const 0, s)
  | .call p => do
    let (v, s') ← take s p
    return (← recall v, s')

def exec (recall : Expr → Result Expr) (s : Store) : Body → Result Expr
  | .ret v => do return (← load recall s v).1
  | .node op l r => do
    let (a, s') ← load recall s l
    let (b, _) ← load recall s' r
    return (match op with | .add => Expr.add | .mul => Expr.mul) a b
  | .bind x v rest => do
    let (a, s') ← load recall s v
    exec recall (put s' x (some (.owned a))) rest
  | .matchZero v yes x other => do
    let (a, s') ← load recall s v
    match a with
    | .const 0 => exec recall s' yes
    | otherVal => exec recall (put s' x (some (.owned otherVal))) other

def boxes (a b : Expr) : Store
  | .arg => none
  | .lhs => some (.boxed a)
  | .rhs => some (.boxed b)

def run (p : Program) : Nat → Expr → Result Expr
  | 0, _ => .error .exhausted
  | n+1, input =>
    match input with
    | .add a b => exec (run p n) (boxes a b) p.add
    | .mul a b => exec (run p n) (boxes a b) p.mul
    | v => exec (run p n) (put (fun _ => none) .arg (some (.owned v))) p.atom

/-- Normal execution in the finite tree semantics. Resource exhaustion of
the host, the stack and the allocator is outside the normal-return claim. -/
def Runs (p : Program) (input output : Expr) : Prop :=
  ∃ depth, run p depth input = .ok output

deriving instance Lean.FromJson, Lean.ToExpr for Local
deriving instance Lean.FromJson, Lean.ToExpr for Bin
deriving instance Lean.FromJson, Lean.ToExpr for Place
deriving instance Lean.FromJson, Lean.ToExpr for Value
deriving instance Lean.FromJson, Lean.ToExpr for Body
deriving instance Lean.FromJson, Lean.ToExpr for Program

example (a b : Expr) : exec (fun e => .ok e) (boxes a b)
    (.node .add (.move (.unbox .lhs)) (.move (.unbox .lhs))) = .error .invalidMove := rfl

end Svr.Owned
