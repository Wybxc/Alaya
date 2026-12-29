import Svr.Rust.Scalar

namespace Svr.Semantics
open Svr.Rust

abbrev Store := Nat → Int

def fits (s : Store) (base : Nat) : List Range → Prop
  | [] => True
  | t :: ts => t.lo ≤ s base ∧ s base ≤ t.hi ∧ fits s (base + 1) ts

def bit (p : Prop) [Decidable p] : Int := if p then 1 else 0

def _root_.Svr.Rust.Op.apply (a b : Int) : Op → Int
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .eq => bit (a = b)
  | .ne => bit (a ≠ b)
  | .lt => bit (a < b)
  | .le => bit (a ≤ b)
  | .and => bit (a = 1 ∧ b = 1)
  | .or => bit (a = 1 ∨ b = 1)

def _root_.Svr.Rust.Scalar.eval (s : Store) : Scalar → Int
  | .num v => v
  | .slot i => s i
  | .bin op a b => op.apply (a.eval s) (b.eval s)

/-- Read all operands from the old state before writing any destinations. -/
def values (s : Store) (es : List Scalar) : Store :=
  fun i => ((es.map (Scalar.eval s))[i]?).getD 0

def update (s : Store) (base width : Nat) (v : Store) : Store :=
  fun i => if base ≤ i ∧ i < base + width then v (i - base) else s i

instance fitsDec (s : Store) (i : Nat) (rs : List Range) : Decidable (fits s i rs) :=
  match rs with
  | [] => isTrue trivial
  | t :: ts =>
    have := fitsDec s (i + 1) ts
    show Decidable (t.lo ≤ s i ∧ s i ≤ t.hi ∧ fits s (i + 1) ts) from inferInstance

end Svr.Semantics
