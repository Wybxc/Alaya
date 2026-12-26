import Alaya.Registry

/-! Two extension paths. Thin interfaces share a type table. General embeddings
also transport constructor keys and type arguments. -/
namespace Alaya

variable {S T : TypeSig} {n : Nat}

/-- A small signature borrows exactly the promised meanings from its client. -/
def restrict {xs ys : List (Decl S)} (h : xs ⊆ ys)
    (J : Interpretation ⟨S, ys⟩) : Interpretation ⟨S, xs⟩ where
  types := J.types
  value c := J.value ⟨c.val, h c.property⟩

def Term.promote {xs ys : List (Decl S)} (h : xs ⊆ ys) {Γ : Ctx ⟨S, xs⟩ n} {a : Ty (Signature.mk S xs).types n} :
    Term ⟨S, xs⟩ n Γ a → Term ⟨S, ys⟩ n Γ a
  | .var v => .var v
  | .const c args => Term.const (s := ⟨S, ys⟩) ⟨c.val, h c.property⟩ args
  | .app f x => .app (f.promote h) (x.promote h)
  | .lam body => .lam (body.promote h)

theorem erase_promote {xs ys : List (Decl S)} (h : xs ⊆ ys) {Γ : Ctx ⟨S, xs⟩ n}
    {a : Ty (Signature.mk S xs).types n} (t : Term ⟨S, xs⟩ n Γ a) : (t.promote h).erase = t.erase := by
  induction t with
  | app _ _ ihf ihx => simp only [Term.promote, Term.erase, ihf, ihx]
  | lam _ ih => simp only [Term.promote, Term.erase, ih]
  | _ => rfl

theorem denote_promote {xs ys : List (Decl S)} (h : xs ⊆ ys)
    (J : Interpretation ⟨S, ys⟩) (η : TyEnv n) {Γ : Ctx ⟨S, xs⟩ n}
    {a : Ty (Signature.mk S xs).types n} (t : Term ⟨S, xs⟩ n Γ a) (ρ : Env J η Γ)
    (δ : Env (restrict h J) η Γ) (agree : ∀ {u} (v : Var Γ u), ρ v = δ v) :
    denote J η ρ (t.promote h) = denote (restrict h J) η δ t := by
  induction t with
  | var v => exact agree v
  | app f x ihf ihx =>
    simp only [Term.promote, denote, ihf ρ δ agree, ihx ρ δ agree]
    <;> rfl
  | lam body ih =>
    funext x
    apply ih (Env.cons (I := J) ρ x) (Env.cons (I := restrict h J) δ x)
    intro u v
    cases v with
    | here => rfl
    | there v => exact agree v
  | _ => rfl

def Fact.promote {xs ys : List (Decl S)} (h : xs ⊆ ys)
    (J : Interpretation ⟨S, ys⟩) (f : Fact (restrict h J)) : Fact J where
  id := f.id
  params := f.params
  statement := f.statement.promote h
  proof η := (denote_promote h J η f.statement (Env.empty (I := J) (η := η))
    (Env.empty (I := restrict h J) (η := η)) (fun v => nomatch v)).mpr (f.proof η)

def TypeCompatible (h : S ⊆ T) (I : TypeInterp S) (J : TypeInterp T) : Prop :=
  ∀ (c : TypeKey S) (args : TyEnv c.val.arity),
    J ⟨c.val, h c.property⟩ args = I c args

theorem Ty.interp_lift {I : TypeInterp S} {J : TypeInterp T} {h : S ⊆ T}
    (compat : TypeCompatible h I J) (η : TyEnv n) (a : Ty S n) :
    (a.lift h).interp J η = a.interp I η := by
  induction a with
  | con c args ih =>
    simp only [lift, interp]
    exact (compat c _).trans (congrArg (I c) (funext ih))
  | arr _ _ ha hb => simp only [lift, interp, ha, hb]
  | _ => rfl

def Decl.lift (h : S ⊆ T) (d : Decl S) : Decl T :=
  ⟨d.id, d.name, d.native, d.scheme.params, d.scheme.body.lift h⟩

def Entry.lift {I : TypeInterp S} {J : TypeInterp T} {h : S ⊆ T}
    (compat : TypeCompatible h I J) (e : Entry I) : Entry J where
  decl := e.decl.lift h
  value η := cast (Ty.interp_lift compat η e.decl.scheme.body).symm (e.value η)

structure Embedding (s t : Signature) where
  types : s.types ⊆ t.types
  decls : ∀ c : ConstKey s, c.val.lift types ∈ t.consts

def Var.map {α β : Type} (f : α → β) {Γ : List α} {a : α} :
    Var Γ a → Var (Γ.map f) (f a)
  | .here => .here
  | .there v => .there (v.map f)

variable {s t : Signature}

def Term.lift (e : Embedding s t) {Γ : Ctx s n} {a : Ty s.types n} :
    Term s n Γ a → Term t n (Γ.map (Ty.lift e.types)) (a.lift e.types)
  | .var v => .var (v.map (Ty.lift e.types))
  | .const c args =>
    (Ty.lift_inst e.types args c.val.scheme.body).symm ▸
      (Term.const (s := t) (Γ := Γ.map (Ty.lift e.types))
        ⟨c.val.lift e.types, e.decls c⟩ fun i => (args i).lift e.types)
  | .app f x => .app (f.lift e) (x.lift e)
  | .lam b => .lam (b.lift e)

structure Compatible (e : Embedding s t) (I : Interpretation s) (J : Interpretation t) : Prop where
  types : TypeCompatible e.types I.types J.types
  values : ∀ (c : ConstKey s) (η : TyEnv c.val.scheme.params),
    cast (Ty.interp_lift types η c.val.scheme.body)
      (J.value ⟨c.val.lift e.types, e.decls c⟩ η) = I.value c η

private theorem List.ofFn_congr_aux {α : Type} : ∀ {k : Nat} {f g : Fin k → α},
    (∀ i, f i = g i) → List.ofFn f = List.ofFn g
  | 0, f, g, _ => by rw [List.ofFn_zero, List.ofFn_zero]
  | k + 1, f, g, h => by
    rw [List.ofFn_succ, List.ofFn_succ, h 0]
    congr 1
    exact List.ofFn_congr_aux (fun i => h i.succ)

/-- A type cast does not change the raw erased syntax. -/
private theorem erase_term_cast {T : Signature} {m : Nat} {Γ : Ctx T m}
    {a b : Ty T.types m} (h : a = b) (x : Term T m Γ a) :
    (h ▸ x).erase = x.erase := by
  cases h
  rfl

private theorem erase_ty_lift {S T : TypeSig} {m : Nat} (h : S ⊆ T) (a : Ty S m) :
    (a.lift h).erase = a.erase := by
  induction a with
  | con c args ih =>
    simp only [Ty.lift, Ty.erase]
    apply congrArg (fun z => RawTy.con c.val.id z)
    exact List.ofFn_congr_aux (f := fun i => (Ty.lift h (args i)).erase)
      (g := fun i => (args i).erase) ih
  | arr _ _ ha hb => simp only [Ty.lift, Ty.erase, ha, hb]
  | _ => rfl

private theorem var_map_index {α β : Type} {Γ : List α} {a : α}
    (f : α → β) (v : Var Γ a) : (v.map f).index = v.index := by
  induction v with
  | here => rfl
  | there v ih => simp only [Var.map, Var.index, ih]

private theorem erase_lift_const {Γ : Ctx s n} (e : Embedding s t)
    (c : ConstKey s) (args : Fin c.val.scheme.params → Ty s.types n) :
    (Term.lift e (Term.const (Γ := Γ) c args)).erase =
      (Term.const (s := s) (Γ := Γ) c args).erase := by
  let hty := Ty.lift_inst e.types args c.val.scheme.body
  have hcast : (hty.symm ▸ (Term.const (s := t) (Γ := Γ.map (Ty.lift e.types))
      ⟨c.val.lift e.types, e.decls c⟩ (fun i => (args i).lift e.types))).erase =
      (Term.const (s := t) (Γ := Γ.map (Ty.lift e.types))
        ⟨c.val.lift e.types, e.decls c⟩ (fun i => (args i).lift e.types)).erase :=
    erase_term_cast hty.symm _
  change (hty.symm ▸ (Term.const (s := t) (Γ := Γ.map (Ty.lift e.types))
      ⟨c.val.lift e.types, e.decls c⟩ (fun i => (args i).lift e.types))).erase = _
  refine hcast.trans ?_
  rw [Term.erase.eq_2, Term.erase.eq_2]
  apply congrArg (fun z => Raw.const c.val.id z)
  exact List.ofFn_congr_aux
    (f := fun i => (Ty.lift e.types (args i)).erase)
    (g := fun i => (args i).erase) (fun i => erase_ty_lift e.types (args i))

theorem erase_lift {Γ : Ctx s n} {a : Ty s.types n}
    (e : Embedding s t) (x : Term s n Γ a) :
    (x.lift e).erase = x.erase := by
  induction x with
  | var v =>
    simp only [Term.lift, Term.erase]
    exact congrArg Raw.var (var_map_index (Ty.lift e.types) v)
  | const c args => exact erase_lift_const e c args
  | app f y ihf ihy =>
    change Raw.app (Term.erase (Term.lift e f)) (Term.erase (Term.lift e y)) = Raw.app f.erase y.erase
    rw [ihf, ihy]
  | lam body ih =>
    change Raw.lam (Ty.erase (Ty.lift e.types _)) (Term.erase (Term.lift e body)) =
      Raw.lam (Ty.erase _) (Term.erase body)
    rw [ih, erase_ty_lift e.types]

private theorem cast_arrow_apply {A A' B B' : Type} (hA : A' = A) (hB : B' = B)
    (hF : (A' → B') = (A → B)) (f : A' → B') (x : A) :
    cast hF f x = cast hB (f (cast hA.symm x)) := by
  cases hA
  cases hB
  cases hF
  rfl

private theorem cast_apply_aux {A A' B B' : Type} (hA : A' = A) (hB : B' = B)
    (hF : (A' → B') = (A → B)) (f : A' → B') (x : A') :
    cast hF f (cast hA x) = cast hB (f x) := by
  cases hA
  cases hB
  cases hF
  rfl

private theorem cast_symm_cancel {α β : Sort u} (h : α = β) (x : β) :
    cast h (cast h.symm x) = x := by
  cases h
  rfl

private theorem cast_symm_cancel' {α β : Sort u} (h : α = β) (x : α) :
    cast h.symm (cast h x) = x := by
  cases h
  rfl

private theorem cast_apply_dependent {α : Sort u} {P : α → Sort v}
    (f : ∀ x, P x) {x y : α} (h : x = y) :
    cast (congrArg P h) (f x) = f y := by
  cases h
  rfl

private theorem denote_term_cast {t : Signature} {n : Nat} {Γ : Ctx t n}
    (J : Interpretation t) (η : TyEnv n) (ρ : Env J η Γ)
    {a b : Ty t.types n} (h : a = b) (x : Term t n Γ a) :
    denote J η ρ (h ▸ x) =
      cast (congrArg (fun z => z.interp J.types η) h) (denote J η ρ x) := by
  cases h
  rfl

private theorem cast_trans_aux {α β γ : Sort u} (h : α = β) (h' : β = γ) (x : α) :
    cast (h.trans h') x = cast h' (cast h x) := by
  cases h
  cases h'
  rfl

theorem denote_lift {Γ : Ctx s n} {a : Ty s.types n}
    (e : Embedding s t) (I : Interpretation s) (J : Interpretation t)
    (hc : Compatible e I J) (η : TyEnv n) (ρ : Env I η Γ)
    (δ : Env J η (Γ.map (Ty.lift e.types)))
    (agree : ∀ {u} (v : Var Γ u),
      cast (Ty.interp_lift hc.types η u) (δ (v.map (Ty.lift e.types))) = ρ v)
    (x : Term s n Γ a) :
    cast (Ty.interp_lift hc.types η a) (denote J η δ (x.lift e)) =
      denote I η ρ x := by
  induction x with
  | var v => exact agree v
  | const c args =>
    rename_i ctx
    let θ : Fin c.val.scheme.params → Ty t.types n := fun i => (args i).lift e.types
    let c' : ConstKey t := ⟨c.val.lift e.types, e.decls c⟩
    let body := c.val.scheme.body
    let hLift := (Ty.lift_inst e.types args body).symm
    let X : Term t n (ctx.map (Ty.lift e.types)) (Ty.inst θ (body.lift e.types)) :=
      Term.const (Γ := ctx.map (Ty.lift e.types)) c' θ
    change cast (Ty.interp_lift hc.types η (body.inst args))
      (denote J η δ (hLift ▸ X)) = denote I η ρ (Term.const c args)
    rw [denote_term_cast]
    simp only [denote, X]
    let origVal : TyEnv c.val.scheme.params := fun i => (args i).interp I.types η
    let liftedVal : TyEnv c.val.scheme.params := fun i => (θ i).interp J.types η
    change cast (Ty.interp_lift hc.types η (body.inst args))
      (cast (congrArg (fun z => z.interp J.types η) hLift)
        (cast (Ty.interp_inst J.types η θ (body.lift e.types)).symm
          (J.value c' liftedVal))) =
      cast (Ty.interp_inst I.types η args body).symm (I.value c origVal)
    have hval : liftedVal = origVal := by
      funext i
      exact Ty.interp_lift hc.types η (args i)
    let hP : Ty.interp J.types liftedVal (body.lift e.types) =
        Ty.interp J.types origVal (body.lift e.types) :=
      congrArg (fun env => Ty.interp J.types env (body.lift e.types)) hval
    have hJshift : cast hP (J.value c' liftedVal) = J.value c' origVal :=
      cast_apply_dependent (fun env => J.value c' env) hval
    have hshift : J.value c' liftedVal = cast hP.symm (J.value c' origVal) :=
      (cast_symm_cancel' hP (J.value c' liftedVal)).symm.trans
        (congrArg (cast hP.symm) hJshift)
    rw [hshift]
    rw [← cast_trans_aux hP.symm (Ty.interp_inst J.types η θ (body.lift e.types)).symm
      (J.value c' origVal)]
    let Hmid := hP.symm.trans (Ty.interp_inst J.types η θ (body.lift e.types)).symm
    rw [← cast_trans_aux Hmid (congrArg (fun z => z.interp J.types η) hLift) (J.value c' origVal)]
    let Hright := Hmid.trans (congrArg (fun z => z.interp J.types η) hLift)
    rw [← cast_trans_aux Hright (Ty.interp_lift hc.types η (body.inst args)) (J.value c' origVal)]
    let H := Hright.trans (Ty.interp_lift hc.types η (body.inst args))
    change cast H (J.value c' origVal) = cast (Ty.interp_inst I.types η args body).symm (I.value c origVal)
    let Ebody := Ty.interp_lift hc.types origVal body
    let TI := Ty.interp_inst I.types η args body
    have hHE : H = Ebody.trans TI.symm := Subsingleton.elim _ _
    rw [hHE]
    have hcast : cast (Ebody.trans TI.symm) (J.value c' origVal) =
        cast TI.symm (cast Ebody (J.value c' origVal)) :=
      cast_trans_aux Ebody TI.symm (J.value c' origVal)
    rw [hcast]
    have hcompat : cast Ebody (J.value c' origVal) = I.value c origVal := by
      simpa only [Ebody, c'] using hc.values c origVal
    rw [hcompat]
  | app f y ihf ihy =>
    rename_i dom cod
    let hA := Ty.interp_lift hc.types η dom
    let hB := Ty.interp_lift hc.types η cod
    let hAB := Ty.interp_lift hc.types η (dom ⇒ᵀ cod)
    let F : (Ty.lift e.types dom).interp J.types η →
        (Ty.lift e.types cod).interp J.types η :=
      denote J η δ (Term.lift e f)
    let u := denote J η δ (Term.lift e y)
    have hF : ((Ty.lift e.types dom).interp J.types η →
        (Ty.lift e.types cod).interp J.types η) =
        (dom.interp I.types η → cod.interp I.types η) := hAB
    change cast hB (F u) = denote I η ρ f (denote I η ρ y)
    rw [← cast_apply_aux (hA := hA) (hB := hB) (hF := hF) (f := F) (x := u)]
    have hif : cast hF F = denote I η ρ f := ihf ρ δ agree
    rw [hif, ihy ρ δ agree]
  | lam body ih =>
    rename_i dom ctx cod
    let hA := Ty.interp_lift hc.types η dom
    let hB := Ty.interp_lift hc.types η cod
    let hAB : ((Ty.lift e.types dom).interp J.types η →
        (Ty.lift e.types cod).interp J.types η) =
        (dom.interp I.types η → cod.interp I.types η) :=
      Ty.interp_lift hc.types η (dom ⇒ᵀ cod)
    let F : (Ty.lift e.types dom).interp J.types η →
        (Ty.lift e.types cod).interp J.types η :=
      fun z => denote J η (Env.cons δ z) (Term.lift e body)
    change cast hAB F = (fun z => denote I η (Env.cons ρ z) body)
    funext z
    rw [cast_arrow_apply (hA := hA) (hB := hB) (hF := hAB) (f := F) (x := z)]
    exact ih (Env.cons ρ z) (Env.cons δ (cast hA.symm z)) (by
      intro u v
      cases v with
      | here => exact cast_symm_cancel hA z
      | there v => exact agree v)

end Alaya
