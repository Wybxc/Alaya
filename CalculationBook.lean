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

run_meta do
  let result ← explicitBook {basis := Standard.profile}
    (include_str "proofs/calculations/strict.json") `CalculationBook.Strict
  unless result.exports.length == 1 do throwError "missing strict bound"

set_option maxRecDepth 32768 in
set_option maxHeartbeats 48000000 in
run_meta do
  let result ← explicitBook {basis := Standard.profile}
    (include_str "proofs/calculations/endpoints.json") `CalculationBook.Endpoints
  unless result.exports.length == 1 do throwError "missing transported filter bound"

theorem filter_length_le (A : Type) (keep : A → Bool) (xs : List A) :
    Nat.le (xs.filter keep).length xs.length :=
  Endpoints.filter_length_le A keep xs

theorem two_steps (n : Int) : ∃ b : Int, n + 1 < b :=
  Strict.two_steps n

theorem chain (a b c d : Int) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) : a ≤ d :=
  Checked.chain a b c d ab bc cd

theorem twice (A : Type) (r s t : A → Prop) (x : A)
    (hx : r x) (f : ∀ a, r a → s a) (g : ∀ a, s a → t a) : t x :=
  Checked.twice A r s t x hx f g

run_meta Svr.audit [``filter_length_le, ``Endpoints.filter_length_le.accounted,
  ``Endpoints.filter_length_le.complete, ``two_steps, ``Strict.two_steps.accounted, ``Strict.two_steps.complete,
  ``chain, ``twice, ``Checked.chain.accounted, ``Checked.through.accounted,
  ``Checked.twice.accounted, ``Checked.chain.complete]
#print axioms two_steps
#print axioms chain
#print axioms twice

end CalculationBook
