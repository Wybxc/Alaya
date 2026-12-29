import Svr.Validation.Stlc.Model

namespace Svr.Stlc

theorem induction (P : Tm → Prop) (v : ∀ i, P (.var i))
    (l : ∀ a t, P t → P (.abs a t))
    (a : ∀ f x, P f → P x → P (.app f x)) : ∀ t, P t :=
  Tm.rec (motive := P) v l a

theorem subVar (s : Nat → Tm) (i : Nat) : sub s (.var i) = s i := rfl
theorem subAbs (s : Nat → Tm) (a : Tp) (t : Tm) :
    sub s (.abs a t) = .abs a (sub (up s) t) := rfl
theorem subApp (s : Nat → Tm) (f x : Tm) :
    sub s (.app f x) = .app (sub s f) (sub s x) := rfl

theorem varInv (g : List Tp) (i : Nat) (a : Tp) : Typed g (.var i) a → lookup g i a := by
  intro h
  cases h with | variableAt p => exact p

theorem absInv (g : List Tp) (a : Tp) (t : Tm) (c : Tp) :
    Typed g (.abs a t) c → ∃ b, c = Tp.arr a b ∧ Typed (a :: g) t b := by
  intro h
  cases h with | abstraction p => exact ⟨_, rfl, p⟩

theorem appInv (g : List Tp) (f x : Tm) (b : Tp) :
    Typed g (.app f x) b → ∃ a, Typed g f (.arr a b) ∧ Typed g x a := by
  intro h
  cases h with | application lhs rhs => exact ⟨_, lhs, rhs⟩

theorem arrowInv (g : List Tp) (a : Tp) (t : Tm) (b c : Tp) :
    Typed g (.abs a t) (.arr b c) → b = a ∧ Typed (a :: g) t c := by
  intro h
  cases h with | abstraction p => exact ⟨rfl, p⟩

theorem castTm (g : List Tp) (f t : Tm) (a : Tp) :
    Typed g f a → f = t → Typed g t a := fun h e => e ▸ h
theorem castTp (g : List Tp) (t : Tm) (a b : Tp) :
    Typed g t a → a = b → Typed g t b := fun h e => e ▸ h

theorem image (g d : List Tp) (s : Nat → Tm) (i : Nat) (a : Tp) :
    Env g d s → lookup g i a → Typed d (s i) a := fun h => h i a
theorem makeAbs (g : List Tp) (a : Tp) (t : Tm) (b : Tp) :
    Typed (a :: g) t b → Typed g (.abs a t) (.arr a b) := Typed.abstraction
theorem makeApp (g : List Tp) (f x : Tm) (a b : Tp) :
    Typed g f (.arr a b) → Typed g x a → Typed g (.app f x) b := Typed.application

theorem noVar (i : Nat) (u : Tm) : Step (.var i) u → False := by
  intro h
  cases h

theorem absurdCase (P : Prop) : False → P := False.elim

theorem bodyStep (a : Tp) (t u : Tm) :
    Step (.abs a t) u → ∃ v, Step t v ∧ u = Tm.abs a v := by
  intro h
  cases h with | body p => exact ⟨_, p, rfl⟩

/-- This covers reductions of an application. It contains no typing premise,
typing conclusion or induction hypothesis. -/
theorem appCases (f x u : Tm) (P : Prop) (h : Step (.app f x) u)
    (beta : ∀ a t, f = Tm.abs a t ∧ u = sub (single x) t → P)
    (left : ∀ v, Step f v ∧ u = Tm.app v x → P)
    (right : ∀ v, Step x v ∧ u = Tm.app f v → P) : P := by
  cases h with
  | beta => exact beta _ _ ⟨rfl, rfl⟩
  | fn e => exact left _ ⟨e, rfl⟩
  | arg e => exact right _ ⟨e, rfl⟩

run_meta Alaya.Language.audit [``induction, ``varInv, ``absInv, ``appInv, ``arrowInv, ``castTm, ``castTp,
  ``image, ``makeAbs, ``makeApp, ``noVar, ``bodyStep, ``appCases]

end Svr.Stlc
