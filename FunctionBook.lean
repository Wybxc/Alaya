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
  unless result.exports.length == 3 do throwError "missing proof function"

theorem trans (A : Type) (a b c : A) (ab : a = b) (bc : b = c) : a = c :=
  Checked.trans A a b c ab bc

theorem unpack (A : Type) (r : A → Prop) (h : ∃ a, r a) : ∃ a, r a :=
  Checked.unpack A r h

theorem apply (A : Type) (r s : A → Prop) (a : A)
    (ha : r a) (step : ∀ x, r x → s x) : s a :=
  Checked.apply A r s a ha step

run_meta Svr.audit [``Basis.without_rules, ``trans, ``unpack, ``apply,
  ``Checked.trans.accounted, ``Checked.unpack.complete, ``Checked.apply.accounted]
#print axioms trans
#print axioms unpack

end FunctionBook
