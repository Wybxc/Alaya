import CompilerTest.Value
import Transforms.Runtime.Correct
import TransformProof

namespace CompilerTest.Model
open Transforms
open Laws.Math.Expressions

/-- Apply the actual execution theorem to an owned input. The witness for
the output uses the same relation, including the selected Box instance. -/
theorem simplify_owned {v : Tree} {input output : Expr}
    (inputOwn : Own selected v input) (run : Runtime.Runs Runtime.simplify input output) :
    (∃ w, Own selected w output) ∧ ∀ ρ, input.eval ρ = output.eval ρ := by
  have h := Runtime.correct.2 input output ((valid_iff _).mpr ⟨v, inputOwn⟩) run
  exact ⟨(valid_iff _).mp h.1, h.2⟩

theorem substitute_owned {v u : Tree} {input value output : Expr} {slot : UInt64}
    (inputOwn : Own selected v input) (valueOwn : Own selected u value)
    (run : Substitution.Runs Substitution.code ⟨input, slot.toNat, value⟩ output) :
    (∃ w, Own selected w output) ∧
      ∀ ρ, input.eval (Substitution.update slot.toNat value ρ) = output.eval ρ := by
  have h := Substitution.correct.2 ⟨input, slot.toNat, value⟩ output
    ⟨(valid_iff _).mpr ⟨v, inputOwn⟩, slot.toNat_lt, (valid_iff _).mpr ⟨u, valueOwn⟩⟩ run
  exact ⟨(valid_iff _).mp h.1, h.2⟩

end CompilerTest.Model
