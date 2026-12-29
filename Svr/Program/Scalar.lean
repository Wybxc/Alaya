import Svr.Rust.Scalar

namespace Svr.Program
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

end Svr.Program
