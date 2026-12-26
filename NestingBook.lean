import Svr.Proof.Module

/-! Block arguments, proof functions and abstract packages in one
staged module. All subprograms must have explicit evidence. -/
namespace NestingBook
open Svr.Proofs
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

run_meta do
  let result ← explicitBook {basis := Standard.profile}
    (include_str "proofs/nesting/program.json") `NestingBook.Checked
  unless result.exports.length == 4 do throwError "missing nested example"

theorem map (A : Type) (r s : A → Prop) (found : ∃ x, r x) (step : ∀ x, r x → s x) :
    ∃ x, s x :=
  Checked.map A r s found step

theorem compose (A : Type) (r s t : A → Prop) (found : ∃ x, r x)
    (first : ∀ x, r x → s x) (second : ∀ x, s x → t x) :
    ∃ x, t x :=
  Checked.compose A r s t found first second

theorem by_cases (A : Type) (a b c : A) (p q : Prop) (split : p ∨ q)
    (left : p → a = b) (right : q → a = b) (next : b = c) : a = c :=
  Checked.by_cases A a b c p q split left right next

theorem strengthen (A : Type) (p : Prop) (h : p) : ∀ x : A, x = x ∧ p :=
  Checked.strengthen A p h

run_meta Svr.audit [``map, ``compose, ``by_cases, ``strengthen, ``Checked.map.accounted,
  ``Checked.compose.accounted, ``Checked.by_cases.accounted, ``Checked.strengthen.accounted,
  ``Checked.map.complete, ``Checked.compose.complete, ``Checked.by_cases.complete,
  ``Checked.strengthen.complete]
#print axioms compose
#print axioms by_cases

end NestingBook
