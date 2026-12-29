import Svr.Logic.Borrow.Protocol

namespace Svr.Logic
open Svr.Semantics LifetimeLogic

/-- A ghost stack follows the real call stack. The caller's reservations
are suspended throughout a call. A return must discharge all local loans
or carry the one outstanding chain to the matching resume instruction. -/
structure Account where
  loans : Svr.Spec.Schedule
  live : Permissions

abbrev Accounts := List Account

inductive Authorized : Config → Accounts → Events → Config → Accounts → Prop where
  | localStep {loans i c s k ps gs es d t qs} :
      AtPoint loans i.body c s ps es qs →
      Authorized (.running i c s k) (⟨loans, ps⟩ :: gs) es (.running i d t k) (⟨loans, qs⟩ :: gs)
  | push {loans callee i c s k ps gs es j x delivery qs} :
      AtPoint loans i.body c s ps es qs → validateSchedule j.body callee = .ok () →
      Trace [] (acquire j.body) (roots j.body) →
      Authorized (.running i c s k) (⟨loans, ps⟩ :: gs) es
        (start j x (⟨i,s,delivery⟩ :: k)) (⟨callee, roots j.body⟩ :: ⟨loans, qs⟩ :: gs)
  | pop {loans i c s k ps gs es r qs} :
      AtPoint loans i.body c s ps es qs → Returned i.body.cfg.layout qs →
      Authorized (.running i c s k) (⟨loans, ps⟩ :: gs) es (.returning r k) gs
  | resume {loans r i s delivery k ps gs es d t qs} :
      (∀ key, ∃ finals, Observations key t ps (requests loans es) qs finals) →
      Authorized (.returning r (⟨i,s,delivery⟩ :: k)) (⟨loans, ps⟩ :: gs) es
        (.running i d t k) (⟨loans, qs⟩ :: gs)

theorem Authorized.running {loans i c s k ps gs es d h}
    (a : Authorized (.running i c s k) (⟨loans, ps⟩ :: gs) es d h) :
    ∃ qs, AtPoint loans i.body c s ps es qs := by
  cases a with
  | localStep pt | push pt _ _ | pop pt _ => exact ⟨_, pt⟩

/-- Every entry in the derivation is an actual small step. -/
inductive Audited : Config → Accounts → Config → Accounts → Prop where
  | refl (c g) : Audited c g c g
  | cons {c d t es g h j} : Step c es d → Authorized c g es d h →
      Audited d h t j → Audited c g t j

variable {c d t : Config} {g h j : Accounts}

theorem Audited.trans (a : Audited c g d h) (b : Audited d h t j) : Audited c g t j := by
  induction a with
  | refl => exact b
  | cons step ok _ ih => exact .cons step ok (ih b)

theorem Audited.path (a : Audited c g d h) : Path c d := by
  induction a with
  | refl => exact .refl _
  | cons step _ _ ih => exact .cons step ih

theorem Audited.progress (a : Audited c g t j) (ne : c ≠ t) :
    (∃ es d, Step c es d) ∧
    ∀ es d, Step c es d → ∃ h, Authorized c g es d h ∧ Audited d h t j := by
  cases a with
  | refl => contradiction
  | cons step ok tail =>
    refine ⟨⟨_, _, step⟩, fun es d actual => ?_⟩
    rcases deterministic step actual with ⟨rfl, rfl⟩
    exact ⟨_, ok, tail⟩

/-- The result is independent of the continuation, even its ghost state. -/
structure Execution (image : Image) (s r : Store) : Prop where
  initial : Trace [] (acquire image.body) (roots image.body)
  audited : ∃ loans, validateSchedule image.body loans = .ok () ∧
    ∀ k gs, Audited (start image s k)
    (⟨loans, roots image.body⟩ :: gs) (.returning r k) gs

theorem Execution.runs {image : Image} {s r : Store} (e : Execution image s r) :
    Runs image s r := by
  obtain ⟨_, _, trace⟩ := e.audited
  exact fun k => (trace k []).path

end Svr.Logic
