import Svr.Logic.Symbolic.Sequence

/-! A common interpretation for Rust bodies. A checked WP gives an actual
return and the protocol transition, even when the continuation is True.
All the executable fragments below are deterministic on successful runs. -/
namespace Svr.Logic
open Svr.Spec

structure Semantics (A B : Type) where
  runs : A → B → Prop
  logical : A → Block B
  advances : A → B → Prop := fun _ _ => True
  deterministic : ∀ a b c, runs a b → runs a c → b = c
  adequate : ∀ a K, wp (logical a) K → ∃ b, runs a b ∧ advances a b ∧ K b

namespace Semantics
variable {A B C : Type} (p : Semantics A B)

theorem implements {c : Contract A B} (h : Checks c p.logical) :
    ∀ a, c.pre a → ∃ b, p.runs a b ∧ c.post a b := by
  intro a pre
  obtain ⟨b, run, _, post⟩ := p.adequate a _ (h a pre)
  exact ⟨b, run, post⟩

theorem refines {c : Contract A B} (h : Checks c p.logical) : c.Refines p.runs := by
  intro a b pre run
  obtain ⟨x, ok, post⟩ := p.implements h a pre
  exact p.deterministic _ _ _ ok run ▸ post

/-- Sequence two executable interpretations through the very same bind
used for purely logical calls. Both protocol transitions are witnessed. -/
def thenDo (q : Semantics B C) : Semantics A C where
  runs a c := ∃ b, p.runs a b ∧ q.runs b c
  logical a := bind (p.logical a) q.logical
  advances a c := ∃ b, p.runs a b ∧ p.advances a b ∧ q.advances b c
  deterministic := by
    rintro a _ _ ⟨b, r, t⟩ ⟨b', r', t'⟩
    cases p.deterministic a b b' r r'
    exact q.deterministic _ _ _ t t'
  adequate := by
    intro a K h
    obtain ⟨b, r, move, next⟩ := p.adequate a _ ((wp_bind ..).mp h)
    obtain ⟨c, t, more, post⟩ := q.adequate b K next
    exact ⟨c, ⟨b, r, t⟩, ⟨b, r, move, more⟩, post⟩

/-- Hide the private evaluation relation of an already verified body.
Its clients must handle every output allowed by the public contract. -/
def ofContract (c : Contract A B) (run : A → B → Prop)
    (total : ∀ a, c.pre a → ∃ b, run a b) (correct : c.Refines run)
    (unique : ∀ a b d, run a b → run a d → b = d) : Semantics A B where
  runs := run
  logical a := invoke c (c.valid_of_total correct total) a ret
  deterministic := unique
  adequate a _ h := by
    have call := (wp_call ..).mp h
    obtain ⟨b, r⟩ := total a call.1
    exact ⟨b, r, trivial, call.2 b (correct a b call.1 r)⟩

end Semantics
end Svr.Logic
