import Svr.Proof.Module

/-! Native exports from a fixed book with inline proof programs.
There is no answer bank or solver in this route. -/
namespace CompositionBook
open Svr.Proofs

set_option maxRecDepth 16384
set_option maxHeartbeats 18000000

run_meta do
  let result ← explicitBook {basis := Standard.profile}
    (include_str "proofs/blocks/program.json") `CompositionBook.Checked
  unless result.exports.length == 10 do throwError "missing block example"

theorem chain (a b c : Nat) (p : Prop) (h₁ : b = a) (h₂ : b = c) : a = c :=
  Checked.chain a b c p h₁ h₂

theorem lift (p : Prop) (h : p) : ∀ x : Nat, x = x → p := Checked.lift p h

theorem keep (A : Type) (r : A → Prop) (q : Prop) (h : ∃ x, r x) (hq : q) :
    (∃ x, r x) ∧ q := Checked.keep A r q h hq

theorem under (p : Prop) (h : p) : ∀ n : Nat, p ∧ n = n := Checked.under p h

theorem abstract_value (A : Type) (r : A → Prop) (h : ∃ a, r a) : ∃ a, r a :=
  Checked.abstract_value A r h

theorem calls (a b c : Nat) (h₁ : b = a) (h₂ : b = c) : a = c ∧ a = b :=
  Checked.calls a b c h₁ h₂

theorem specialize_under (A : Type) (r s : A → Prop) (step : ∀ a, r a → s a) :
    ∀ a, r a → s a := Checked.specialize_under A r s step

theorem by_cases (A : Type) (a b c : A) (p q : Prop) (split : p ∨ q)
    (left : p → a = b) (right : q → a = b) (next : b = c) : a = c :=
  Checked.by_cases A a b c p q split left right next

theorem decide (p q r : Prop) (yes : p → q) (no : ¬p → r) (to_q : r → q) : q :=
  Checked.decide p q r yes no to_q

run_meta Svr.audit [``chain, ``by_cases, ``decide, ``calls, ``specialize_under, ``lift, ``keep, ``under, ``abstract_value,
  ``Checked.chain.accounted, ``Checked.under.accounted, ``Checked.abstract_value.accounted]
#print axioms chain
#print axioms under
#print axioms abstract_value

end CompositionBook
