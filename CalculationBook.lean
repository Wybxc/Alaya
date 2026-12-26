import Svr.Proof.Module
import Svr.Proof.Recovery

/-! The verifier receives neither witnesses for type parameters nor
inference hints. Applications have fully explicit specializations. -/
namespace CalculationBook
open Svr.Proofs
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

run_meta do
  let result ← explicitBook {basis := Standard.profile}
    (include_str "proofs/calculations/program.json") `CalculationBook.Checked
  unless result.exports.length == 3 do throwError "missing calculation"

theorem chain (a b c d : Int) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) : a ≤ d :=
  Checked.chain a b c d ab bc cd

theorem twice (A : Type) (r s t : A → Prop) (x : A)
    (hx : r x) (f : ∀ a, r a → s a) (g : ∀ a, s a → t a) : t x :=
  Checked.twice A r s t x hx f g

run_meta Svr.audit [``chain, ``twice, ``Checked.chain.accounted, ``Checked.through.accounted,
  ``Checked.twice.accounted, ``Checked.chain.complete]
#print axioms chain
#print axioms twice

end CalculationBook
