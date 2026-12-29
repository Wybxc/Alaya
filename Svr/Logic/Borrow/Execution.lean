import Svr.Logic.Borrow.Protocol

namespace Svr.Logic
open Svr.Semantics LifetimeLogic

/-- A ghost stack follows the real call stack. The caller's reservations
are suspended throughout a call. A return must discharge all local loans
or carry the one outstanding chain to the matching resume instruction. -/
abbrev Accounts := List Permissions

inductive Authorized : Config → Accounts → Events → Config → Accounts → Prop where
  | localStep {i c s k ps gs es d t qs} :
      AtPoint i.body c s ps es qs →
      Authorized (.running i c s k) (ps :: gs) es (.running i d t k) (qs :: gs)
  | push {i c s k ps gs es j x delivery qs} :
      AtPoint i.body c s ps es qs → Trace [] (acquire j.body) (roots j.body) →
      Authorized (.running i c s k) (ps :: gs) es
        (start j x (⟨i,s,delivery⟩ :: k)) (roots j.body :: qs :: gs)
  | pop {i c s k ps gs es r qs} :
      AtPoint i.body c s ps es qs → Returned i.body.cfg.layout qs →
      Authorized (.running i c s k) (ps :: gs) es (.returning r k) gs
  | resume {r i s delivery k ps gs es d t qs} :
      (∀ key, ∃ finals, Observations key t ps es qs finals) →
      Authorized (.returning r (⟨i,s,delivery⟩ :: k)) (ps :: gs) es
        (.running i d t k) (qs :: gs)

theorem Authorized.running {i c s k ps gs es d h}
    (a : Authorized (.running i c s k) (ps :: gs) es d h) :
    ∃ qs, AtPoint i.body c s ps es qs := by
  cases a with
  | localStep pt | push pt _ | pop pt _ => exact ⟨_, pt⟩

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
  audited : ∀ k gs, Audited (start image s k) (roots image.body :: gs) (.returning r k) gs

theorem Execution.runs {image : Image} {s r : Store} (e : Execution image s r) :
    Runs image s r := fun k => (e.audited k []).path

end Svr.Logic
