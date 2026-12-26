import Svr.Proof.Module

/-! Native statements checked from staged explicit functions. The
verification catalog is fixed here, independently of the producer. -/
namespace FunctionBook
open Svr.Proofs

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

run_meta do
  let result ← explicitBook {basis := Standard.profile.without "Eq.trans"}
    (include_str "proofs/functions/program.json") `FunctionBook.Checked
  unless result.exports.length == 5 do throwError "missing proof function"

theorem trans (A : Type) (a b c : A) (ab : a = b) (bc : b = c) : a = c :=
  Checked.trans A a b c ab bc

theorem unpack (A : Type) (r : A → Prop) (h : ∃ a, r a) : ∃ a, r a :=
  Checked.unpack A r h

theorem apply (A : Type) (r s : A → Prop) (a : A)
    (ha : r a) (step : ∀ x, r x → s x) : s a :=
  Checked.apply A r s a ha step

theorem map (A : Type) (r s : A → Prop)
    (h : ∃ a, r a) (step : ∀ a, r a → s a) : ∃ a, s a :=
  Checked.map A r s h step

theorem two_steps (n : Int) : ∃ b : Int, n + 1 < b :=
  Checked.two_steps n

run_meta Svr.audit [``map, ``two_steps, ``Checked.map.accounted, ``Checked.two_steps.accounted]
run_meta Svr.audit [``Basis.without_rules, ``trans, ``unpack, ``apply,
  ``Checked.trans.accounted, ``Checked.unpack.complete, ``Checked.apply.accounted]
#print axioms trans
#print axioms unpack

end FunctionBook
