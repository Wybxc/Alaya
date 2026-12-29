import Svr.Validation.Borrow.Link
import Svr.Validation.Model.Contract

namespace SafeProvider
open Svr.Borrow Svr.Model.Selection

def code := Selector.Program.branch false .gt .left .right
def source := include_str "../../../examples/borrowing/src/safe.rs"
theorem linked : Selector.render code = source := by decide +kernel

theorem verified : Implements .larger instances.larger (Selector.run code) := by
  apply check_larger
  intro p _
  simp only [code, Selector.select, Selector.Cmp.test, decide_eq_true_eq]
  split <;> simp only [Svr.Borrow.get] <;> omega

theorem provides : Provides (Selector.run code) larger := as_larger verified

theorem result : Selector.render code = source ∧ Client.Correct (Selector.run code) :=
  ⟨linked, Client.correct provides⟩

run_meta Alaya.Language.audit [``linked, ``verified, ``provides, ``result]
#print axioms SafeProvider.result
end SafeProvider
