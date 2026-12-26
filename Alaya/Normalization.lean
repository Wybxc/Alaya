import Alaya.Term

/-! Strong normalization of the typed full β relation.  The main theorem of
this module is independent of the executable normalization strategy; it is
connected to it in `Alaya.Transform`. -/
namespace Alaya

variable {s : Signature} {n : Nat} {Γ Δ Ξ : Ctx s n} {a b : Ty s.types n}

theorem subst_id (x : Term s n Γ a) : x.subst (fun v => Term.var v) = x := by
  induction x with
  | var v => rfl
  | const => rfl
  | app f y ihf ihy => simp only [Term.subst, ihf, ihy]
  | lam body ih =>
    rename_i dom ctx cod
    simp only [Term.subst]
    apply congrArg Term.lam
    have hup : @Sub.up s n ctx ctx dom (fun {u} (v : Var ctx u) => Term.var v) =
        (fun {u} (v : Var (dom :: ctx) u) => Term.var v) := by
      funext u v
      cases v <;> rfl
    rw [hup]
    exact ih

theorem weaken_subst_single (x : Term s n Γ b) (u : Term s n Γ a) :
    (x.weaken (b := a)).subst (Sub.single u) = x := by
  rw [Term.weaken, subst_rename]
  have h : (fun {u_1} (v : Var Γ u_1) => Sub.single u (Var.there v)) =
      (fun {u_1} (v : Var Γ u_1) => Term.var v) := by
    funext u_1 v
    rfl
  rw [h]
  exact subst_id x

theorem beta_subst (body : Term s n (a :: Γ) b) (arg : Term s n Γ a)
    (σ : Sub s Γ Δ) :
    (body.beta arg).subst σ = (body.subst (Sub.up σ)).beta (arg.subst σ) := by
  unfold Term.beta
  rw [subst_compose]
  symm
  rw [subst_compose]
  congr 1
  funext ty v
  cases v with
  | here => rfl
  | there v =>
    simp only [Sub.up, Sub.single, Term.subst]
    exact weaken_subst_single (σ v) (arg.subst σ)

theorem beta_rename (body : Term s n (a :: Γ) b) (arg : Term s n Γ a)
    (r : Ren Γ Δ) :
    (body.beta arg).rename r = (body.rename (Ren.up r)).beta (arg.rename r) := by
  unfold Term.beta
  rw [rename_subst]
  symm
  rw [subst_rename]
  congr 1
  funext ty v
  cases v with
  | here => rfl
  | there v => rfl

def Term.tag {s : Signature} {n : Nat} {Γ : Ctx s n} {a : Ty s.types n} :
    Term s n Γ a → Nat
  | .var _ => 0
  | .const .. => 1
  | .app .. => 2
  | .lam .. => 3

theorem Term.tag_rename {x : Term s n Γ a} (r : Ren Γ Δ) :
    (x.rename r).tag = x.tag := by
  induction x with
  | var => rfl
  | const => rfl
  | app => rfl
  | lam => rfl

/-- Compatible, full typed β reduction. -/
inductive BetaStep {s : Signature} {n : Nat} :
    {Γ : Ctx s n} → {a : Ty s.types n} → Term s n Γ a → Term s n Γ a → Prop where
  | beta {Γ : Ctx s n} {a cod : Ty s.types n}
      (fn : Term s n Γ (a ⇒ᵀ cod)) (body : Term s n (a :: Γ) cod) (arg : Term s n Γ a)
      (hf : fn = Term.lam body) : BetaStep (Term.app fn arg) (body.beta arg)
  | appL {Γ : Ctx s n} {dom a : Ty s.types n}
      {f f' : Term s n Γ (dom ⇒ᵀ a)} {arg : Term s n Γ dom} :
      BetaStep f f' → BetaStep (Term.app f arg) (Term.app f' arg)
  | appR {Γ : Ctx s n} {dom a : Ty s.types n}
      {f : Term s n Γ (dom ⇒ᵀ a)} {arg arg' : Term s n Γ dom} :
      BetaStep arg arg' → BetaStep (Term.app f arg) (Term.app f arg')
  | lam {Γ : Ctx s n} {a cod : Ty s.types n}
      {body body' : Term s n (a :: Γ) cod} :
      BetaStep body body' → BetaStep (Term.lam body) (Term.lam body')

theorem BetaStep.rename {t u : Term s n Γ a} (h : BetaStep t u) :
    ∀ {Δ : Ctx s n} (r : Ren Γ Δ), BetaStep (t.rename r) (u.rename r) := by
  induction h with
  | beta fn body arg hf =>
    intro Δ r
    cases hf
    simp only [Term.rename, beta_rename]
    exact BetaStep.beta (Term.lam (body.rename (Ren.up r))) (body.rename (Ren.up r))
      (arg.rename r) rfl
  | appL _ ih =>
    intro Δ r
    simp only [Term.rename]
    exact BetaStep.appL (ih r)
  | appR _ ih =>
    intro Δ r
    simp only [Term.rename]
    exact BetaStep.appR (ih r)
  | lam _ ih =>
    intro Δ r
    simp only [Term.rename]
    exact BetaStep.lam (ih (Ren.up r))

theorem BetaStep.subst {t u : Term s n Γ a} (h : BetaStep t u) :
    ∀ {Δ : Ctx s n} (σ : Sub s Γ Δ), BetaStep (t.subst σ) (u.subst σ) := by
  induction h with
  | beta fn body arg hf =>
    intro Δ σ
    cases hf
    simp only [Term.subst]
    rw [beta_subst body arg σ]
    exact BetaStep.beta (Term.lam (body.subst (Sub.up σ)))
      (body.subst (Sub.up σ)) (arg.subst σ) rfl
  | appL _ ih =>
    intro Δ σ
    simp only [Term.subst]
    exact BetaStep.appL (ih σ)
  | appR _ ih =>
    intro Δ σ
    simp only [Term.subst]
    exact BetaStep.appR (ih σ)
  | lam _ ih =>
    intro Δ σ
    simp only [Term.subst]
    exact BetaStep.lam (ih (Sub.up σ))

theorem BetaStep.source_tag {t u : Term s n Γ a} (h : BetaStep t u) :
    t.tag = 2 ∨ t.tag = 3 := by
  induction h with
  | beta fn body arg hf =>
    left
    rfl
  | appL _ ih =>
    left
    rfl
  | appR _ ih =>
    left
    rfl
  | lam _ ih =>
    right
    rfl

inductive Star {s : Signature} {n : Nat} {Γ : Ctx s n} {a : Ty s.types n} :
    Term s n Γ a → Term s n Γ a → Prop where
  | refl (x : Term s n Γ a) : Star x x
  | tail {x y z : Term s n Γ a} : Star x y → BetaStep y z → Star x z

namespace Star

theorem single {x y : Term s n Γ a} (h : BetaStep x y) : Star x y :=
  tail (refl x) h

theorem trans {x y z : Term s n Γ a} (hxy : Star x y) (hyz : Star y z) : Star x z := by
  induction hyz generalizing x with
  | refl => exact hxy
  | tail _ hstep ih => exact tail (ih hxy) hstep

theorem rename {x y : Term s n Γ a} (h : Star x y) :
    ∀ {Δ : Ctx s n} (r : Ren Γ Δ), Star (x.rename r) (y.rename r) := by
  induction h with
  | refl =>
    intro Δ r
    exact refl _
  | tail _ hstep ih =>
    intro Δ r
    exact tail (ih r) (hstep.rename r)

theorem subst {x y : Term s n Γ a} (h : Star x y) :
    ∀ {Δ : Ctx s n} (σ : Sub s Γ Δ), Star (x.subst σ) (y.subst σ) := by
  induction h with
  | refl =>
    intro Δ σ
    exact refl _
  | tail _ hstep ih =>
    intro Δ σ
    exact tail (ih σ) (hstep.subst σ)

theorem lam {body body' : Term s n (a :: Γ) b} (h : Star body body') :
    Star (Term.lam body) (Term.lam body') := by
  induction h with
  | refl => exact refl _
  | tail _ hstep ih => exact tail ih (BetaStep.lam hstep)

theorem appL {f f' : Term s n Γ (a ⇒ᵀ b)} (h : Star f f') (arg : Term s n Γ a) :
    Star (Term.app f arg) (Term.app f' arg) := by
  induction h with
  | refl => exact refl _
  | tail _ hstep ih => exact tail ih (BetaStep.appL hstep)

theorem appR (f : Term s n Γ (a ⇒ᵀ b)) {arg arg' : Term s n Γ a} (h : Star arg arg') :
    Star (Term.app f arg) (Term.app f arg') := by
  induction h with
  | refl => exact refl _
  | tail _ hstep ih => exact tail ih (BetaStep.appR hstep)

theorem subst_congr {σ τ : Sub s Γ Δ} {x : Term s n Γ a}
    (h : ∀ {u} (v : Var Γ u), Star (σ v) (τ v)) :
    Star (x.subst σ) (x.subst τ) := by
  induction x generalizing Δ with
  | var v => exact h v
  | const => exact refl _
  | app f y ihf ihy =>
    exact (appL (ihf h) _).trans (appR _ (ihy h))
  | lam body ih =>
    apply lam
    apply ih
    intro u v
    cases v with
    | here => exact refl _
    | there v => exact (h v).rename Var.there

end Star

def SN {s : Signature} {n : Nat} {Γ : Ctx s n} {a : Ty s.types n}
    (t : Term s n Γ a) : Prop :=
  Acc (fun y x => BetaStep x y) t




private theorem tag_cast_index {s : Signature} {n : Nat} {Γ : Ctx s n}
    {a b : Ty s.types n} (p : a = b) (x : Term s n Γ a) :
    (p ▸ x).tag = x.tag := by
  cases p
  rfl

private theorem lam_inv_cast {s : Signature} {n : Nat} {Γ Δ : Ctx s n}
    {dom cod : Ty s.types n} (body : Term s n (dom :: Δ) cod) :
    ∀ {a : Ty s.types n} (x : Term s n Γ a) (r : Ren Γ Δ)
      (p : (dom ⇒ᵀ cod) = a),
      x.rename r = p ▸ Term.lam body →
      ∃ orig : Term s n (dom :: Γ) cod,
        x = p ▸ Term.lam orig ∧ orig.rename (Ren.up r) = body := by
  intro a x
  induction x with
  | var v =>
    rename_i ctx
    intro r p h
    have htag := congrArg Term.tag h
    rw [Term.tag_rename, tag_cast_index] at htag
    simp [Term.tag] at htag
  | const c args =>
    rename_i ctx
    intro r p h
    have htag := congrArg Term.tag h
    rw [Term.tag_rename, tag_cast_index] at htag
    simp [Term.tag] at htag
  | app f y ihf ihy =>
    rename_i ctx dom0 cod0
    intro r p h
    have htag := congrArg Term.tag h
    rw [Term.tag_rename, tag_cast_index] at htag
    simp [Term.tag] at htag
  | lam orig =>
    rename_i ctx dom1 cod1
    intro r p h
    cases p
    simp only [Term.rename] at h
    exact ⟨orig, rfl, (Term.lam.injEq _ _).mp h⟩

private theorem beta_step_rename_lift {x : Term s n Γ a} :
    ∀ {Δ : Ctx s n} (r : Ren Γ Δ) {v : Term s n Δ a},
      BetaStep (x.rename r) v → ∃ u, BetaStep x u ∧ u.rename r = v := by
  induction x with
  | var v =>
    intro Δ r v hv
    have ht := hv.source_tag
    rw [Term.tag_rename] at ht
    simp [Term.tag] at ht
  | const c args =>
    intro Δ r v hv
    have ht := hv.source_tag
    rw [Term.tag_rename] at ht
    simp [Term.tag] at ht
  | app f arg ihf iharg =>
    rename_i dom cod
    intro Δ r v hv
    simp only [Term.rename] at hv
    cases hv with
    | beta =>
      rename_i body' hf
      obtain ⟨orig, hforig, horig⟩ :=
        lam_inv_cast (Δ := Δ) (dom := dom) (cod := cod) body' f r rfl hf
      refine ⟨orig.beta arg, BetaStep.beta f orig arg hforig, ?_⟩
      rw [beta_rename, horig]
    | appL hstep =>
      obtain ⟨f', hfstep, hfeq⟩ := ihf r hstep
      exact ⟨Term.app f' arg, BetaStep.appL hfstep, by simp only [Term.rename, hfeq]⟩
    | appR hstep =>
      obtain ⟨arg', hargstep, hargeq⟩ := iharg r hstep
      exact ⟨Term.app f arg', BetaStep.appR hargstep, by simp only [Term.rename, hargeq]⟩
  | lam body ih =>
    rename_i dom ctx cod
    intro Δ r v hv
    simp only [Term.rename] at hv
    cases hv with
    | lam hstep =>
      obtain ⟨body', hbstep, hbeq⟩ := ih (Ren.up r) hstep
      exact ⟨Term.lam body', BetaStep.lam hbstep, by simp only [Term.rename, hbeq]⟩

theorem SN.rename {t : Term s n Γ a} (h : SN t) (r : Ren Γ Δ) :
    SN (t.rename r) := by
  induction h with
  | intro x hacc ih =>
    constructor
    intro y hy
    obtain ⟨u, hstep, huy⟩ := beta_step_rename_lift (x := x) r hy
    rw [← huy]
    exact ih u hstep

theorem SN.rename_reflect {t : Term s n Γ a} (r : Ren Γ Δ)
    (h : SN (t.rename r)) : SN t := by
  revert t
  intro t h
  refine (Acc.rec (motive := fun x _ => ∀ t : Term s n Γ a, x = t.rename r → SN t) ?_ h) t rfl
  intro x _ ih t ht
  subst x
  constructor
  intro u hu
  exact ih (u.rename r) (hu.rename r) u rfl

theorem SN.var {v : Var Γ a} : SN (Term.var v) := by
  constructor
  intro y hy
  have ht := hy.source_tag
  simp [Term.tag] at ht

theorem SN.const {Γ : Ctx s n} (c : ConstKey s)
    (args : Fin c.val.scheme.params → Ty s.types n) :
    SN (Term.const (Γ := Γ) c args) := by
  constructor
  intro y hy
  have ht := hy.source_tag
  simp [Term.tag] at ht

theorem SN.app_left {f : Term s n Γ (a ⇒ᵀ b)} {arg : Term s n Γ a}
    (h : SN (Term.app f arg)) : SN f := by
  revert f arg
  intro f arg h
  refine (Acc.rec (motive := fun x _ =>
    ∀ {A : Ty s.types n} (f : Term s n Γ (A ⇒ᵀ b)) (arg : Term s n Γ A),
      x = Term.app f arg → SN f) ?_ h) f arg rfl
  intro x _ ih A f arg hx
  subst x
  constructor
  intro f' hstep
  exact ih (Term.app f' arg) (BetaStep.appL hstep) f' arg rfl

def Red {s : Signature} {n : Nat} : (a : Ty s.types n) → {Γ : Ctx s n} →
    Term s n Γ a → Prop
  | .arr A B, Γ, t =>
      ∀ {Δ : Ctx s n} (r : Ren Γ Δ) (u : Term s n Δ A),
        Red A u → Red B (Term.app (t.rename r) u)
  | _, _, t => SN t

theorem Red.rename {a : Ty s.types n} {t : Term s n Γ a} (r : Ren Γ Δ)
    (h : Red a t) : Red a (t.rename r) := by
  induction a generalizing Γ with
  | arr A B ihA ihB =>
    intro Ξ q u hu
    rw [rename_comp t r q]
    exact h (fun v => q (r v)) u hu
  | param => exact SN.rename h r
  | con => exact SN.rename h r
  | prop => exact SN.rename h r

theorem Red.step {a : Ty s.types n} {t u : Term s n Γ a}
    (h : Red a t) (hs : BetaStep t u) : Red a u := by
  induction a generalizing Γ with
  | param => exact h.inv hs
  | con => exact h.inv hs
  | prop => exact h.inv hs
  | arr A B ihA ihB =>
    intro Δ r v hv
    have h1 : Red B (Term.app (t.rename r) v) := h r v hv
    exact ihB h1 (BetaStep.appL (hs.rename r))

theorem Red.star {a : Ty s.types n} {t u : Term s n Γ a}
    (h : Red a t) (hs : Star t u) : Red a u := by
  induction hs with
  | refl => exact h
  | tail _ hstep ih => exact ih.step hstep

private theorem Red.cr {s : Signature} {n : Nat} :
    (a : Ty s.types n) →
      (∀ {Γ : Ctx s n} (t : Term s n Γ a), Red a t → SN t) ∧
      (∀ {Γ : Ctx s n} (t : Term s n Γ a), t.tag ≠ 3 →
        (∀ u, BetaStep t u → Red a u) → Red a t) := by
  intro a
  induction a with
  | param _ =>
      constructor
      · intro Γ t h
        exact h
      · intro Γ t htag hred
        constructor
        intro u hu
        exact hred u hu
  | prop =>
      constructor
      · intro Γ t h
        exact h
      · intro Γ t htag hred
        constructor
        intro u hu
        exact hred u hu
  | con c args ih =>
      constructor
      · intro Γ t h
        exact h
      · intro Γ t htag hred
        constructor
        intro u hu
        exact hred u hu
  | arr A B ihA ihB =>
      constructor
      · intro Γ t h
        let u0 : Term s n (A :: Γ) A := .var .here
        have hvarTag : u0.tag ≠ 3 := by
          simp [u0, Term.tag]
        have hvarNoRed : ∀ u, BetaStep u0 u → Red A u := by
          intro u hu
          have ht := hu.source_tag
          simp [u0, Term.tag] at ht
        have hu0 : Red A u0 := ihA.2 u0 hvarTag hvarNoRed
        have hredB : Red B (Term.app (t.rename Var.there) u0) :=
          h Var.there u0 hu0
        have hsnApp : SN (Term.app (t.rename Var.there) u0) :=
          ihB.1 _ hredB
        exact SN.rename_reflect Var.there (SN.app_left hsnApp)
      · intro Γ t htag hred
        intro Δ r v hv
        have snv : SN v := ihA.1 (t := v) hv
        revert hv t
        refine Acc.rec (motive := fun v _ =>
          ∀ (t : Term s n Γ (A ⇒ᵀ B)), t.tag ≠ 3 →
            (∀ u, BetaStep t u → Red (A ⇒ᵀ B) u) →
            Red A v → Red B (Term.app (t.rename r) v)) ?_ snv
        intro v _ ihv t htag hred hv
        apply ihB.2 (Term.app (t.rename r) v)
        · simp [Term.tag]
        · intro w hw
          cases hw with
          | beta fn body arg hf =>
              have hft : (t.rename r).tag = 3 := by
                have := congrArg Term.tag hf
                simpa [Term.tag] using this
              rw [Term.tag_rename] at hft
              exact (htag hft).elim
          | appL hstep =>
              obtain ⟨t', htstep, hteq⟩ := beta_step_rename_lift (x := t) (r := r) hstep
              have hred' : Red B (Term.app (t'.rename r) v) :=
                (hred t' htstep) r v hv
              rwa [hteq] at hred'
          | appR hstep =>
              exact ihv _ hstep t htag hred (Red.step hv hstep)

theorem Red.sn {a : Ty s.types n} {t : Term s n Γ a} (h : Red a t) : SN t :=
  (Red.cr a).1 t h

theorem Red.neutral {a : Ty s.types n} {t : Term s n Γ a}
    (htag : t.tag ≠ 3) (hred : ∀ u, BetaStep t u → Red a u) : Red a t :=
  (Red.cr a).2 t htag hred

theorem Red.var {v : Var Γ a} : Red a (Term.var v) := by
  apply Red.neutral
  · simp [Term.tag]
  · intro u hu
    have ht := hu.source_tag
    simp [Term.tag] at ht

theorem Red.const {Γ : Ctx s n} (c : ConstKey s)
    (args : Fin c.val.scheme.params → Ty s.types n) :
    Red (c.val.scheme.body.inst args) (Term.const (Γ := Γ) c args) := by
  apply Red.neutral
  · simp [Term.tag]
  · intro u hu
    have ht := hu.source_tag
    simp [Term.tag] at ht

theorem Red.app_lam {body : Term s n (a :: Γ) b} {arg : Term s n Γ a}
    (hsnBody : SN body) (hsnArg : SN arg)
    (hbeta : Red b (body.beta arg)) :
    Red b (Term.app (Term.lam body) arg) := by
  revert arg
  refine Acc.rec (motive := fun body _ =>
    ∀ {arg : Term s n Γ a}, SN arg → Red b (body.beta arg) →
      Red b (Term.app (Term.lam body) arg)) ?_ hsnBody
  intro body haccBody ihBody arg hsnArg
  refine Acc.rec (motive := fun arg _ =>
    Red b (body.beta arg) → Red b (Term.app (Term.lam body) arg)) ?_ hsnArg
  intro arg haccArg ihArg hbeta
  have hsnArg' : SN arg := Acc.intro arg haccArg
  apply Red.neutral
  · simp [Term.tag]
  · intro w hw
    cases hw with
    | beta fn body' arg' hf =>
        have hbEq : body = body' := (Term.lam.injEq _ _).mp hf
        subst body'
        exact hbeta
    | appL hstep =>
        cases hstep with
        | lam hbody =>
            exact ihBody _ hbody hsnArg'
              (Red.step hbeta (BetaStep.subst hbody (Sub.single arg)))
    | appR hstep =>
        rename_i arg'
        have hβstar : Star (body.beta arg) (body.beta arg') := by
          apply Star.subst_congr (x := body) (σ := Sub.single arg) (τ := Sub.single arg')
          intro u v
          cases v with
          | here => exact Star.single hstep
          | there v => exact Star.refl _
        exact ihArg arg' hstep (Red.star hbeta hβstar)

private def SubExtend {s : Signature} {n : Nat} {Γ Δ : Ctx s n} {a : Ty s.types n}
    (σ : Sub s Γ Δ) (u : Term s n Δ a) : Sub s (a :: Γ) Δ
  | _, .here => u
  | _, .there v => σ v

private theorem beta_extend (body : Term s n (a :: Γ) b)
    (σ : Sub s Γ Δ) (u : Term s n Δ a) :
    (body.subst (Sub.up σ)).beta u = body.subst (SubExtend σ u) := by
  unfold Term.beta
  rw [subst_compose]
  congr 1
  funext ty v
  cases v with
  | here => rfl
  | there v =>
      change ((σ v).weaken).subst (Sub.single u) = σ v
      exact weaken_subst_single (σ v) u

private theorem beta_rename_subst (body : Term s n (a :: Γ) b)
    (σ : Sub s Γ Δ) (q : Ren Δ Ξ) (v : Term s n Ξ a) :
    ((body.subst (Sub.up (b := a) σ)).rename (Ren.up q)).beta v =
      body.subst (SubExtend (fun {u} (x : Var Γ u) => (σ x).rename q) v) := by
  let σq : Sub s Γ Ξ := fun {u} (x : Var Γ u) => (σ x).rename q
  have hbody : (body.subst (Sub.up (b := a) σ)).rename (Ren.up q) =
      body.subst (Sub.up (b := a) σq : Sub s (a :: Γ) (a :: Ξ)) := by
    rw [rename_subst]
    have hEq : (fun {u : Ty s.types n} (w : Var (a :: Γ) u) =>
        (Sub.up (b := a) σ w).rename (Ren.up q)) =
        (Sub.up (b := a) σq : Sub s (a :: Γ) (a :: Ξ)) := by
      funext u w
      cases w with
      | here => rfl
      | there w => exact weaken_rename_up (σ w) q
    rw [hEq]
  unfold Term.beta
  rw [hbody]
  exact beta_extend body _ v

theorem Red.subst {t : Term s n Γ a} {Δ : Ctx s n} (σ : Sub s Γ Δ)
    (hσ : ∀ {u} (v : Var Γ u), Red u (σ v)) :
    Red a (t.subst σ) := by
  induction t generalizing Δ with
  | var v => exact hσ v
  | const c args => exact Red.const c args
  | app f x ihf ihx =>
      rename_i dom cod
      have hf : Red (dom ⇒ᵀ cod) (f.subst σ) := ihf σ hσ
      have hx : Red dom (x.subst σ) := ihx σ hσ
      have happ : Red cod (Term.app ((f.subst σ).rename (fun v => v)) (x.subst σ)) :=
        hf (fun v => v) (x.subst σ) hx
      rw [rename_id (f.subst σ)] at happ
      simpa only [Term.subst] using happ
  | lam body ih =>
      rename_i dom ctx cod
      simp only [Term.subst]
      intro Ξ q v hv
      have hbodyRed : Red cod (body.subst (Sub.up (b := dom) σ)) := by
        apply ih
        intro u w
        cases w with
        | here => exact Red.var
        | there w =>
            simpa only [Sub.up, Term.weaken] using Red.rename Var.there (hσ w)
      have hbodyQRed : Red cod ((body.subst (Sub.up (b := dom) σ)).rename (Ren.up q)) :=
        Red.rename (Ren.up q) hbodyRed
      have hsnBody : SN ((body.subst (Sub.up (b := dom) σ)).rename (Ren.up q)) :=
        Red.sn hbodyQRed
      have hsnArg : SN v := Red.sn hv
      let σq : Sub s ctx Ξ := fun {u} (x : Var ctx u) => (σ x).rename q
      have hβRed : Red cod (((body.subst (Sub.up (b := dom) σ)).rename (Ren.up q)).beta v) := by
        rw [beta_rename_subst body σ q v]
        apply ih (SubExtend σq v)
        intro u w
        cases w with
        | here => exact hv
        | there w => exact Red.rename q (hσ w)
      simp only [Term.rename]
      exact Red.app_lam hsnBody hsnArg hβRed

theorem SN.of_term (t : Term s n Γ a) : SN t := by
  have hred : Red a (t.subst (fun {u} (v : Var Γ u) => Term.var v)) :=
    Red.subst (fun {u} (v : Var Γ u) => Term.var v) (fun v => Red.var)
  rw [subst_id t] at hred
  exact Red.sn hred

end Alaya
