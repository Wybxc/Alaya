import Alaya.Syntax.Support
import Alaya.Semantics.Denotation

/-! Agreement on the direct references of an open term suffices to reuse its meaning. -/

namespace Alaya

variable {s : Signature} {I J : Interpretation s} {n : Nat} {η : TyEnv n}
  {Γ : Ctx s n} {a : Ty s.types n} {D E : IdSet}

/-- Type interpretations stay fixed. Values may differ outside `ids`. -/
structure AgreeOn (I J : Interpretation s) (ids : IdSet) : Prop where
  types : J.types = I.types
  values : ∀ c : ConstKey s, c.val.id ∈ ids → ∀ θ : TyEnv c.val.scheme.params,
    cast (congrArg (fun m => c.val.scheme.body.interp m θ) types) (J.value c θ) = I.value c θ

theorem AgreeOn.refl (I : Interpretation s) (D : IdSet) : AgreeOn I I D :=
  ⟨rfl, fun _ _ _ => rfl⟩

theorem AgreeOn.mono (h : AgreeOn I J D) (incl : ∀ id, id ∈ E → id ∈ D) : AgreeOn I J E :=
  ⟨h.types, fun c hc => h.values c (incl _ hc)⟩

def EnvAgree (types : J.types = I.types) (ρ : Env I η Γ) (δ : Env J η Γ) : Prop :=
  ∀ {u} (v : Var Γ u), cast (congrArg (fun m => u.interp m η) types) (δ v) = ρ v

/-- Denotation locality, including free variables, binders and polymorphic constants. -/
theorem denote_congr (t : Term s n Γ a) (h : AgreeOn I J t.support)
    (ρ : Env I η Γ) (δ : Env J η Γ) (agree : EnvAgree h.types ρ δ) :
    cast (congrArg (fun m => a.interp m η) h.types) (denote J η δ t) = denote I η ρ t := by
  cases I with | mk m p =>
  cases J with | mk m' q =>
  have eq : m' = m := h.types
  subst m'
  induction t with
  | var v => exact agree v
  | const c args =>
    have hc : c.val.id ∈ (∅ : IdSet).insert c.val.id := by simp
    have value : ∀ θ, q c θ = p c θ := fun θ => h.values c hc θ
    simp only [denote, cast_eq, value]
  | app f x ihf ihx =>
    have hl := ihf ρ δ (h.mono fun _ hm => Std.TreeSet.mem_union_of_left hm) agree
    have hr := ihx ρ δ (h.mono fun _ hm => Std.TreeSet.mem_union_of_right hm) agree
    simp only [cast_eq] at hl hr
    simp only [denote, cast_eq, hl, hr]
  | lam body ih =>
    funext x
    apply ih (Env.cons ρ x) (Env.cons δ x) h
    intro u v
    cases v with
    | here => rfl
    | there v => exact agree v

end Alaya
