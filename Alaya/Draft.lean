import Alaya.Pattern
import Alaya.Link

/-! Experimental proof obligations. This module is deliberately isolated from
the executable, the public API and the audited M0 examples. -/
namespace Alaya.Draft

variable {s t : Signature} {n : Nat} {Γ Δ : Ctx s n} {a b : Ty s.types n}

theorem rename_id (x : Term s n Γ a) : x.rename (fun v => v) = x := by sorry

theorem subst_compose {Ξ : Ctx s n} (x : Term s n Γ a)
    (f : Sub s Γ Δ) (g : Sub s Δ Ξ) :
    (x.subst f).subst g = x.subst (fun v => (f v).subst g) := by sorry

theorem strengthen_weaken (x : Term s n Γ a) :
    (x.weaken (b := b)).strengthen = some x := by sorry

theorem strengthen_exact (x : Term s n (b :: Γ) a) (y : Term s n Γ a)
    (h : x.strengthen = some y) : y.weaken = x := by sorry

theorem lower_shift (x : Raw) (k d : Nat) : (x.shift k d).lower k d = some x := by sorry

theorem lower_exact (x y : Raw) (k d : Nat) (h : x.lower k d = some y) :
    y.shift k d = x := by sorry

theorem match_types (holes : List (Ty s.types n)) (p : Pattern) (raw : Raw)
    (m : Match s n Γ p raw) (ok : Pattern.run s n Γ holes p raw = .ok m) :
    ∀ e ∈ m.solutions, holes[e.1]? = some e.2.1 := by sorry

theorem step_sound (I : Interpretation s) (η : TyEnv n) (ρ : Env I η Γ)
    (x y : Term s n Γ a) (step : x.step = some y) :
    denote I η ρ y = denote I η ρ x := by sorry

theorem normalize_sound (I : Interpretation s) (η : TyEnv n) (ρ : Env I η Γ)
    (x : Term s n Γ a) (fuel : Nat) :
    denote I η ρ (x.normalize fuel).term = denote I η ρ x := by sorry

theorem normal_stuck (x y : Term s n Γ a) (fuel : Nat)
    (h : x.normalize fuel = .normal y) : y.step = none := by sorry

theorem normalization (x : Term s n Γ a) :
    ∃ k y, x.normalize k = .normal y := by sorry

theorem erase_lift (e : Embedding s t) (x : Term s n Γ a) :
    (x.lift e).erase = x.erase := by sorry

theorem denote_lift (e : Embedding s t) (I : Interpretation s) (J : Interpretation t)
    (hc : Compatible e I J) (η : TyEnv n) (ρ : Env I η Γ)
    (δ : Env J η (Γ.map (Ty.lift e.types)))
    (agree : ∀ {u} (v : Var Γ u),
      cast (Ty.interp_lift hc.types η u) (δ (v.map (Ty.lift e.types))) = ρ v)
    (x : Term s n Γ a) :
    cast (Ty.interp_lift hc.types η a) (denote J η δ (x.lift e)) =
      denote I η ρ x := by sorry

theorem checker_complete (types : (s.types.map TypeDecl.id).Nodup)
    (consts : (s.consts.map Decl.id).Nodup) (x : Term s n Γ a) :
    (checkAs s n Γ x.erase a).toOption.isSome := by sorry

end Alaya.Draft
