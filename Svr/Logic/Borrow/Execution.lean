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

inductive Authorized : Machine → Accounts → Events → Machine → Accounts → Prop where
  | localStep {loans i c f k ps gs es d h t qs} :
      AtPoint loans i.body c h f ps es qs →
      Authorized ⟨running i c f k,h⟩ (⟨loans, ps⟩ :: gs) es ⟨running i d f k,t⟩ (⟨loans, qs⟩ :: gs)
  | push {loans callee i c f k ps gs es j lent args delivery qs h m} :
      AtPoint loans i.body c h f ps es qs → validateSchedule j.body callee = .ok () →
      Trace [] (acquire j.body) (roots j.body) →
      start j h lent args (⟨i,f,delivery,c.registers,f.pointers i.body c,f.fields⟩ :: k) = some m →
      Authorized ⟨running i c f k,h⟩ (⟨loans, ps⟩ :: gs) es
        m (⟨callee, roots j.body⟩ :: ⟨loans, qs⟩ :: gs)
  | pop {loans i c f k ps gs es r qs h} :
      AtPoint loans i.body c h f ps es qs → Returned i.body.cfg.signature qs →
      Authorized ⟨running i c f k,h⟩ (⟨loans, ps⟩ :: gs) es ⟨.returning r k,h.close f.first⟩ gs
  | resume {loans r i f delivery k ps gs es d h t qs c} :
      (∀ key, ∃ finals, Observations key (observeCells t f) ps (requests loans es) qs finals) →
      Authorized ⟨.returning r (⟨i,f,delivery,c.registers,f.pointers i.body c,f.fields⟩ :: k),h⟩ (⟨loans, ps⟩ :: gs) es
        ⟨running i d f k,t⟩ (⟨loans, qs⟩ :: gs)

theorem Authorized.running {loans i c f h k ps gs es d g}
    (a : Authorized ⟨Svr.Semantics.running i c f k,h⟩ (⟨loans, ps⟩ :: gs) es d g) :
    ∃ qs, AtPoint loans i.body c h f ps es qs := by
  cases a with
  | localStep pt | push pt _ _ _ | pop pt _ => exact ⟨_, pt⟩

/-- A record of the actual steps, retained as a postcondition. -/
inductive Audited : Machine → Accounts → Machine → Accounts → Prop where
  | refl (c g) : Audited c g c g
  | cons {c d t es g h j} : Step c es d → Authorized c g es d h →
      Audited d h t j → Audited c g t j

variable {c d t : Machine} {g h j : Accounts}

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

/-- Observable termination, including lifetime compliance of the complete run. -/
structure Execution (image : Image) (s r : Values) : Prop where
  initial : Trace [] (acquire image.body) (roots image.body)
  audited : ∃ loans m final ptr, validateSchedule image.body loans = .ok () ∧
    image.launch s = some m ∧ Audited m [⟨loans, roots image.body⟩] ⟨.returning ⟨r,ptr⟩ [],final⟩ []

theorem Execution.runs {image : Image} {s r : Values} (e : Execution image s r) :
    Runs image s r := by
  obtain ⟨_, _, _, _, _, launch, trace⟩ := e.audited
  exact ⟨_,_,_,launch,trace.path⟩

end Svr.Logic
