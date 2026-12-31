import CompilerTest.Registry
import Laws.Math.ExpressionModel

/-! By-value ownership for the 64-bit expression fragment. Each child stands
for the contents of a separate owned box. Addresses cannot be observed. -/
namespace CompilerTest.Model
open Laws.Math.Expressions

inductive Tree where
  | const (n : Int64)
  | var (i : UInt64)
  | add (x y : Tree)
  | mul (x y : Tree)

def Valid : Expr → Prop
  | .const c => -(2^63 : Int) ≤ c ∧ c < (2^63 : Int)
  | .var i => i < 2^64
  | .add a b | .mul a b => Valid a ∧ Valid b

def Tree.model : Tree → Expr
  | .const n => .const n.toInt
  | .var i => .var i.toNat
  | .add x y => .add x.model y.model
  | .mul x y => .mul x.model y.model

/-- Constructor selection must be unambiguous. Test arity after lookup so a
duplicate with a different arity cannot hide behind the right one. -/
def Declaration.lookup (d : Declaration) (name : String) (fields : Nat) : Option String := do
  let ⟨.expr, .cases rows, .value⟩ := d | none
  let [row] := rows.filter (·.concrete == name) | none
  guard (row.fields == fields)
  return row.logical

def binary (r : Registry) (tag : String) (x y : Option Expr) : Option Expr := do
  guard (r.boxed = ⟨.expr, .deref, .boxed⟩)
  let a ← x
  let b ← y
  match r.tree.lookup tag 2 with
  | some "Add" => return .add a b
  | some "Mul" => return .mul a b
  | _ => none

/-- Interpret the selected relation independently of the intended model.
Missing, ill-sorted, or ambiguous cases fail on the corresponding value. -/
def interpret (r : Registry) : Tree → Option Expr
  | .const n => do
    guard (r.integer = ⟨.int, .integer, .value⟩ ∧ r.small = ⟨.int, .integer, .value⟩ ∧
      r.tree.lookup "Const" 1 = some "Const")
    return .const n.toInt
  | .var i => do
    guard (r.index = ⟨.nat, .natural, .value⟩ ∧ r.tree.lookup "Var" 1 = some "Var")
    return .var i.toNat
  | .add x y => binary r "Add" (interpret r x) (interpret r y)
  | .mul x y => binary r "Mul" (interpret r x) (interpret r y)

def Own (r : Registry) (v : Tree) (e : Expr) := interpret r v = some e

theorem interpreted (v : Tree) : interpret selected v = some v.model := by
  induction v with
  | const | var => rfl
  | add _ _ left right | mul _ _ left right =>
    rw [interpret, left, right]
    rfl

theorem own_iff (v : Tree) (e : Expr) : Own selected v e ↔ v.model = e := by
  rw [Own, interpreted, Option.some.injEq]

theorem Tree.valid (v : Tree) : Valid v.model := by
  induction v with
  | const n => exact ⟨n.le_toInt, n.toInt_lt⟩
  | var i => exact i.toNat_lt
  | add _ _ left right | mul _ _ left right => exact ⟨left, right⟩

theorem representable {e : Expr} (h : Valid e) : ∃ v : Tree, v.model = e := by
  induction e with
  | const c =>
    exact ⟨.const (.ofInt c), congrArg Expr.const (Int64.toInt_ofInt_of_le h.1 h.2)⟩
  | var i =>
    exact ⟨.var (.ofNatLT i h), congrArg Expr.var UInt64.toNat_ofNatLT⟩
  | add _ _ left right =>
    obtain ⟨x, rfl⟩ := left h.1
    obtain ⟨y, rfl⟩ := right h.2
    exact ⟨.add x y, rfl⟩
  | mul _ _ left right =>
    obtain ⟨x, rfl⟩ := left h.1
    obtain ⟨y, rfl⟩ := right h.2
    exact ⟨.mul x y, rfl⟩

/-- This identifies the existing verifier domain exactly, including both
machine bounds. A mathematical expression alone cannot create an owned tree. -/
theorem valid_iff (e : Expr) : Valid e ↔ ∃ v, Own selected v e := by
  simp only [own_iff]
  exact ⟨representable, by rintro ⟨v, rfl⟩; exact v.valid⟩

end CompilerTest.Model
