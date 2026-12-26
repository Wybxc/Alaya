import Alaya.Program.Block

/-!
An independent big-step semantics for the finite symbolic block language.
A run is one possible logical outcome under a fixed interpretation. In
particular, opening an existential allows *every* satisfying witness. This
semantics describes logical evaluation. It makes no claim about a runtime
program or a proof search engine.
-/

namespace Alaya.Program.Block

inductive Outcome (α : Type) where
  | next
  | returned (value : α)
  | failed

variable {α : Type}

/-- Failed assertions and missing witnesses are explicit outcomes.
Sequencing continues only after normal fallthrough. -/
inductive Run : Block α → Outcome α → Prop where
  | skip : Run .skip .next
  | ret (x : α) : Run (.ret x) (.returned x)
  | haveOk {p : Prop} (hp : p) : Run (.haveFact p) .next
  | haveFail {p : Prop} (hp : ¬ p) : Run (.haveFact p) .failed
  | callOk {p q : Prop} {f : p → q} (hp : p) : Run (.call p q f) .next
  | callFail {p q : Prop} {f : p → q} (hp : ¬ p) : Run (.call p q f) .failed
  | seqNext (first : Run s .next) (rest : Run t o) : Run (.seq s t) o
  | seqReturn {x : α} (first : Run s (.returned x)) : Run (.seq s t) (.returned x)
  | seqFail (first : Run s .failed) : Run (.seq s t) .failed
  | yes {p : Prop} {h : p ∨ ¬p} (hp : p) (branch : Run s o) : Run (.split p h s t) o
  | no {p : Prop} {h : p ∨ ¬p} (hp : ¬ p) (branch : Run t o) : Run (.split p h s t) o
  | choose {β : Type} {p : β → Prop} {body : β → Block α} {x : β}
      (hx : p x) (branch : Run (body x) o) : Run (.choose p body) o
  | empty {β : Type} {p : β → Prop} {body : β → Block α}
      (missing : ¬ ∃ x, p x) : Run (.choose p body) .failed

/-- With classical case analysis every block has an outcome, possibly failure. -/
theorem total (b : Block α) : ∃ o, Run b o := by
  induction b with
  | skip => exact ⟨_, .skip⟩
  | ret x => exact ⟨_, .ret x⟩
  | haveFact p =>
    by_cases h : p
    · exact ⟨_, .haveOk h⟩
    · exact ⟨_, .haveFail h⟩
  | call p q _ =>
    by_cases h : p
    · exact ⟨_, .callOk h⟩
    · exact ⟨_, .callFail h⟩
  | seq _ _ ha hb =>
    obtain ⟨o, ho⟩ := ha
    cases o with
    | next => obtain ⟨_, h⟩ := hb; exact ⟨_, .seqNext ho h⟩
    | returned _ => exact ⟨_, .seqReturn ho⟩
    | failed => exact ⟨_, .seqFail ho⟩
  | split _ cover _ _ ha hb =>
    rcases cover with h | h
    · obtain ⟨_, ho⟩ := ha
      exact ⟨_, .yes h ho⟩
    · obtain ⟨_, ho⟩ := hb
      exact ⟨_, .no h ho⟩
  | choose p _ ih =>
    by_cases ex : ∃ x, p x
    · obtain ⟨x, hx⟩ := ex
      obtain ⟨_, ho⟩ := ih x
      exact ⟨_, .choose hx ho⟩
    · exact ⟨_, .empty ex⟩

def accepts (K : Prop) (R : α → Prop) : Outcome α → Prop
  | .next => K
  | .returned x => R x
  | .failed => False

def Safe (b : Block α) (K : Prop) (R : α → Prop) : Prop :=
  ∀ o, Run b o → accepts K R o

variable {s : Block α} {K : Prop} {R : α → Prop}

/-- Sufficiency uses only the evidence supplied by the block. -/
theorem safe_of_obligations (h : obligations s K R) : Safe s K R := by
  intro o run
  induction run generalizing K with
  | skip | ret => exact h
  | haveOk hp => exact h.2 hp
  | haveFail hp | callFail hp => exact hp h.1
  | @callOk _ _ f hp => exact h.2 (f hp)
  | seqNext _ _ a b => exact b (a h)
  | seqReturn _ ih | seqFail _ ih =>
    rw [obligations] at h
    have hv := ih h
    exact hv
  | yes hp _ ih => exact ih (h.1 hp)
  | no hp _ ih => exact ih (h.2 hp)
  | choose hx _ ih => exact ih (h.2 _ hx)
  | empty missing => exact missing h.1

/-- Necessity uses classical reasoning to recover a required proposition
from the fact that its failure is impossible. -/
theorem obligations_of_safe (h : Safe s K R) : obligations s K R := by
  induction s generalizing K with
  | skip => exact h _ .skip
  | ret x => exact h _ (.ret x)
  | haveFact p =>
    exact ⟨Classical.byContradiction (fun hp => h _ (.haveFail hp)), fun hp => h _ (.haveOk hp)⟩
  | call p q f =>
    have hp : p := Classical.byContradiction (fun hn => h _ (.callFail hn))
    exact ⟨hp, fun _ => h _ (.callOk hp)⟩
  | seq a b left right =>
    apply left
    intro o run
    cases o with
    | next => exact right fun _ hb => h _ (.seqNext run hb)
    | returned _ => exact h _ (.seqReturn run)
    | failed => exact h _ (.seqFail run)
  | split p _ _ _ yes no =>
    exact ⟨fun hp => yes fun _ ho => h _ (.yes hp ho), fun hn => no fun _ ho => h _ (.no hn ho)⟩
  | choose p _ ih =>
    exact ⟨Classical.byContradiction (fun hn => h _ (.empty hn)),
      fun x hx => ih x fun _ ho => h _ (.choose hx ho)⟩

/-- At each interpretation the generated condition is sufficient, and any
other sufficient precondition implies it. The order is logical implication. -/
theorem weakest (b : Block α) (K : Prop) (R : α → Prop) (P : Prop) :
    (P → Safe b K R) ↔ (P → obligations b K R) :=
  ⟨fun h hp => obligations_of_safe (h hp), fun h hp => safe_of_obligations (h hp)⟩

end Alaya.Program.Block
