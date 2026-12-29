import Svr.Logic.WP
import Svr.Semantics.Scalar
import Svr.Rust.CFG

/-! A proof point is an identity at execution time. Its logical interpretation
keeps either the local cut or the WP of the remaining program as a named goal. -/
namespace Svr.Program
open Svr.Semantics
open Svr.Logic
open Svr.Rust Lean

inductive Method where
  | auto
  | hole
  | exact (fact : Scalar)
  | rule (name : String) (args : List Scalar) (premises : List (Option Scalar))
  deriving ToExpr

@[irreducible] def VC (_ : Point) (_ : Method) (_ : Store) (p : Prop) : Prop := p

/-- Keep the author's local claim intact until its evidence has been
matched. In particular simplification must not erase both sides of a
reflexive comparison before applying the requested rule. -/
@[irreducible] def Assertion (s : Store) (test : Scalar) : Prop := test.eval s = 1

def checkpoint (_where : Point) (_how : Method) (s : Store) (cut : Option Scalar)
    (body : Block Store) : Block Store :=
  match cut with
  | none => body
  | some test => establish (test.eval s = 1) body

theorem wp_checkpoint (point : Point) (how : Method) (s : Store) (cut : Option Scalar)
    (body : Block Store) (K : Store → Prop) :
    wp (checkpoint point how s cut body) K ↔
      match cut with
      | none => VC point how s (wp body K)
      | some test => VC point how s (Assertion s test) ∧ (test.eval s = 1 → wp body K) := by
  cases cut <;> simp only [checkpoint, VC, Assertion, wp_establish]

theorem checkpoint_next {p : Point} {how : Method} {s : Store} {cut : Option Scalar}
    {body : Block Store} {K : Store → Prop} (h : wp (checkpoint p how s cut body) K) :
    wp body K := by
  cases cut with
  | none => exact h
  | some => exact h.2 h.1

end Svr.Program
