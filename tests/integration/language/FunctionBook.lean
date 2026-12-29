import Alaya.Language.Checking.Module

/-! Native statements checked from staged explicit functions. The
verification catalog is fixed here, independently of the producer. -/
namespace FunctionBook
open Alaya.Language

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

run_meta do
  let _ ← explicitBook {basis := Standard.profile.without "Eq.trans"}
    (include_str "../../../target/alaya/books/values.json") `FunctionBook.Checked
  let _ ← explicitBook {basis := Standard.profile}
    (include_str "../../../target/alaya/books/functions.json") `FunctionBook.Functions

theorem trans (A : Type) (a b c : A) (ab : a = b) (bc : b = c) : a = c :=
  Checked.trans A a b c ab bc

theorem unpack (A : Type) (r : A → Prop) (h : ∃ a, r a) : ∃ a, r a :=
  Checked.unpack A r h

theorem either (p q : Prop) (h : p ∨ q) : p ∨ q := Checked.either p q h

theorem identity (p : Prop) (h : p) : p := Checked.identity p h

theorem apply (A : Type) (r s : A → Prop) (a : A)
    (ha : r a) (step : ∀ x, r x → s x) : s a :=
  Functions.apply A r s a ha step

theorem map (A : Type) (r s : A → Prop)
    (h : ∃ a, r a) (step : ∀ a, r a → s a) : ∃ a, s a :=
  Functions.map A r s h step

theorem two_steps (n : Int) : ∃ b : Int, n + 1 < b :=
  Functions.two_steps n

/-- Even when existence follows from a specific witness supplied by
a client, the client cannot assume that all possible results are that
witness or that the predicate determines one value. -/
theorem not_determined :
    let r : Bool → Prop := fun _ => True
    (∃ b, r b) ∧ ¬ (∀ b, r b → b = true) ∧ ¬ (∀ a b, r a → r b → a = b) := by
  intro r
  exact ⟨unpack Bool r ⟨true, trivial⟩, fun h => Bool.false_ne_true (h false trivial),
    fun h => Bool.false_ne_true (h false true trivial trivial)⟩

run_meta Alaya.Language.audit [``either, ``identity, ``not_determined, ``map, ``two_steps, ``Functions.map.accounted, ``Functions.two_steps.accounted]
run_meta Alaya.Language.audit [``Basis.without_rules, ``trans, ``unpack, ``apply,
  ``Checked.trans.accounted, ``Checked.unpack.complete, ``Functions.apply.accounted]

end FunctionBook
