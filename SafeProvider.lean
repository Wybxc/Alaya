import Svr.Borrow.Link

namespace SafeProvider
open Svr.Borrow

def code := Selector.Program.branch false .gt .left .right
def source := include_str "crates/borrow/src/safe.rs"
theorem linked : Selector.render code = source := by decide +kernel

theorem provides : Provides (Selector.run code) larger := by
  apply (Selector.provides_larger _).mpr
  intro p _
  simp only [code, Selector.select, Selector.Cmp.test, decide_eq_true_eq, maximum]
  split <;> simp only [Svr.Borrow.get] <;> omega

theorem result : Selector.render code = source ∧ Client.Correct (Selector.run code) :=
  ⟨linked, Client.correct provides⟩

run_meta Alaya.Language.audit [``linked, ``provides, ``result]
#print axioms SafeProvider.result
end SafeProvider
