import LifetimeLogic.Loan

/-! A prophecy is a proposition true at every legal completion of the
current state. Resolution requires actual completion. -/
namespace LifetimeLogic

variable {S A E F : Type}
inductive Future (step : S → Name → A → Except E S) (s : S) : S → Prop where
  | now : Future step s s
  | later {t u : S} (prefixSteps : Future step s t) (γ : Name) (a : A)
      (accepted : step t γ a = .ok u) : Future step s u

def Observation (step : S → Name → A → Except E S) (sealed : S → Prop)
    (valuation : S → F) (s : S) (P : F → Prop) : Prop :=
  ∀ t, Future step s t → sealed t → P (valuation t)

variable {step : S → Name → A → Except E S} {sealed : S → Prop}
  {valuation : S → F} {s t u : S} {P : F → Prop}

theorem Observation.resolve (obs : Observation step sealed valuation s P)
    (done : sealed s) : P (valuation s) :=
  obs s .now done

theorem Future.trans (h : Future step s t) (k : Future step t u) : Future step s u := by
  induction k with
  | now => exact h
  | later _ γ a accepted ih => exact .later ih γ a accepted

theorem Observation.mono (obs : Observation step sealed valuation s P)
    (f : Future step s t) : Observation step sealed valuation t P :=
  fun u more => obs u (f.trans more)

end LifetimeLogic
