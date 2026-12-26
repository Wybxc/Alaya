import Alaya.Library.Proof

/-!
A common fragment for comparing three approaches. A leaf proposes one
directed rewrite of 0 + (x + i) to x + i or its reverse. Different offsets
prevent all the proof terms from collapsing into identical subexpressions.
The mathematical goal depends only on the supplied endpoints.
-/

namespace ProofBench

inductive Batch where
  | leaf (offset : Nat) (forward before after : Bool)
  | pair (left right : Batch)

def side (x i : Nat) (zero : Bool) : Nat :=
  if zero then 0 + (x + i) else x + i

def Batch.goal : Batch → Nat → Prop
  | .leaf i _ a b, x => side x i a = side x i b
  | .pair l r, x => l.goal x ∧ r.goal x

def Batch.check : Batch → Bool
  | .leaf _ forward a b => (a == forward) && (b == !forward)
  | .pair l r => l.check && r.check

theorem Batch.sound (batch : Batch) (x : Nat) (ok : batch.check = true) :
    batch.goal x := by
  induction batch with
  | leaf i d a b =>
    cases d <;> cases a <;> cases b <;> simp_all [check, goal, side]
  | pair l r hl hr =>
    have h := Bool.and_eq_true _ _ |>.mp ok
    exact ⟨hl h.1, hr h.2⟩

example : (Batch.leaf 4 false true false).check = false := rfl
example : (Batch.leaf 4 true true true).check = false := rfl

/-- Distinct declarations bound to True, outside the support of a tiny goal.
Use named closed constants because the final theorem mentions the entire library. -/
def large (n : Nat) : Alaya.Library Alaya.Integers.model :=
  ⟨Alaya.Collections.lib.entries ++ (List.range n).map fun i =>
    ⟨⟨s!"pad{i}", "pad", "True", 0, .prop⟩, fun _ => True⟩⟩

def smallLibrary := large 100
def mediumLibrary := large 1000
def largeLibrary := large 10000

end ProofBench
