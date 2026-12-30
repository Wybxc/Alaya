import Alaya.Language.Linking.Meaning
import Svr.DependencyAudit

/-! These denotations, counterexamples and dependency checks are independent
of the Rust elaborator. Neither proof book needs a spatial logic profile. -/
namespace Judgments
open Alaya.Language
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

run_meta do
  let _ ← Archive.link Standard.profile (include_str "ordered.json")
    `Judgments.Ordered (some "ordered")
  let _ ← Archive.link Standard.profile (include_str "outcomes.json")
    `Judgments.Outcomes (some "outcomes")

variable {A : Type}

def framed (l r : List A) (p : List A → Prop) (word : List A) : Prop :=
  ∃ w, word = l ++ (w ++ r) ∧ p w

theorem alternatives (l r w : List A) (p q : List A → Prop) (a b : Prop) :
    framed l r p w → a ∨ b →
    (∀ x, a → p x → q x) → (∀ x, b → p x → q x) → framed l r q w :=
  Ordered.alternatives A l r w p q a b

theorem order_matters :
    framed [0] [2] (· = [1]) [0, 1, 2] ∧ ¬framed [2] [0] (· = [1]) [0, 1, 2] := by
  exact ⟨⟨[1], rfl, rfl⟩, fun ⟨_, h, _⟩ => by cases h⟩

def both (out : A → Prop) (p q : (A → Prop) → Prop) : Prop :=
  ∃ left right : A → Prop, (∀ r, (out r → left r ∨ right r) ∧ (left r ∨ right r → out r)) ∧
    (p left ∧ q right)

theorem overlap (out : A → Prop) (p : (A → Prop) → Prop) :
    p out → both out p p :=
  Outcomes.overlap A out p

theorem either_value (x y : A) :
    both (fun v => v = x ∨ v = y) (· = fun v => v = x) (· = fun v => v = y) :=
  Outcomes.either_value A x y

theorem missing_outcome :
    ¬both (· = true) (· = fun v => v = true) (· = fun v => v = false) := by
  rintro ⟨_, _, cover, rfl, rfl⟩
  cases (cover false).2 (.inr rfl)

run_meta do
  let roots := [``alternatives, ``overlap, ``either_value]
  Svr.DependencyAudit.check roots [``Ordered.classify, ``Standard.disjunction,
    ``Standard.orLeft, ``Exists.elim, ``Eq.mpr] []
  for n in ← Svr.DependencyAudit.references roots do
    if (`Alaya.BI).isPrefixOf n || (`Noel).isPrefixOf n || (`Svr).isPrefixOf n then
      throwError "unexpected spatial or program dependency {n}"
  Alaya.Language.audit roots
end Judgments
