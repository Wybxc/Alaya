import Alaya.Typing.Instantiation
import Alaya.Semantics.Denotation

/-! Specializing an erased polymorphic term produces the syntax of a typed
term whose meaning is given by the corresponding type assignment. -/

namespace Alaya

variable {S : TypeSig} {k m n : Nat}

/-- Instantiating a declaration's type scheme and then its arguments
agrees with first specializing the arguments. -/
theorem Ty.inst_inst (θ : Fin n → Ty S m) (args : Fin k → Ty S n) (a : Ty S k) :
    (a.inst args).inst θ = a.inst (fun i => (args i).inst θ) := by
  induction a with
  | con c ts ih => simp only [inst, tabulate_eq]; exact congrArg _ (funext ih)
  | arr _ _ ha hb => simp only [inst, ha, hb]
  | _ => rfl

private theorem instantiate_args (ts : List RawTy) :
    ∀ {k : Nat} (f g : Fin k → RawTy), (∀ i, (f i).instantiate ts = .ok (g i)) →
      ((List.ofFn f).foldr RawArgs.cons .nil).instantiate ts =
        .ok ((List.ofFn g).foldr RawArgs.cons .nil)
  | 0, f, g, _ => by rw [List.ofFn_zero, List.ofFn_zero]; rfl
  | k + 1, f, g, h => by
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [List.foldr_cons, RawArgs.instantiate, h 0,
      instantiate_args ts (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)]
    rfl

theorem Ty.instantiate_erase (θ : Fin n → Ty S m) (a : Ty S n) :
    a.erase.instantiate (List.ofFn fun i => (θ i).erase) = .ok (a.inst θ).erase := by
  induction a with
  | param i => simp [erase, inst, RawTy.instantiate, i.isLt]
  | prop => rfl
  | arr _ _ ha hb => simp only [erase, inst, RawTy.instantiate, ha, hb]; rfl
  | con c ts ih =>
    simp only [erase, inst, tabulate_eq, RawTy.con, RawTy.instantiate]
    rw [instantiate_args _ (fun i => (ts i).erase) (fun i => ((ts i).inst θ).erase) ih]
    rfl

private theorem instantiate_list (θ : Fin n → Ty S m) :
    ∀ {k : Nat} (args : Fin k → Ty S n),
      (List.ofFn fun i => (args i).erase).mapM
          (RawTy.instantiate (List.ofFn fun i => (θ i).erase)) =
        .ok (List.ofFn fun i => ((args i).inst θ).erase)
  | 0, args => by rw [List.ofFn_zero, List.ofFn_zero]; rfl
  | k + 1, args => by
    rw [List.ofFn_succ, List.ofFn_succ, List.mapM_cons]
    simp only [Ty.instantiate_erase, instantiate_list θ (fun i => args i.succ)]
    rfl

-- Instantiation changes type codes, so the two values may have Lean types
-- equal by Ty.interp_inst without being definitionally equal.
private theorem app_heq {A B A' B' : Type} {f : A → B} {g : A' → B'} {x : A} {y : A'}
    (ha : A = A') (hb : B = B') (hf : HEq f g) (hx : HEq x y) : HEq (f x) (g y) := by
  cases ha
  cases hb
  rw [eq_of_heq hf, eq_of_heq hx]

private theorem lam_heq {A B A' B' : Type} {f : A → B} {g : A' → B'}
    (ha : A = A') (hb : B = B') (h : ∀ x y, HEq x y → HEq (f x) (g y)) : HEq f g := by
  cases ha
  cases hb
  exact heq_of_eq (funext fun x => eq_of_heq (h x x HEq.rfl))

variable {s : Signature} {Γ : Ctx s n} {Δ : Ctx s m} {a : Ty s.types n}

/-- The map on variables keeps the same indices while changing their types.
This allows inserting a closed body under any number of caller binders. -/
private theorem specialize (t : Term s n Γ a) (θ : Fin n → Ty s.types m)
    (r : ∀ {u}, Var Γ u → Var Δ (u.inst θ)) (indices : ∀ {u} (v : Var Γ u), (r v).index = v.index) :
    ∃ u : Term s m Δ (a.inst θ),
      t.erase.instantiateTypes (List.ofFn fun i => (θ i).erase) = .ok u.erase ∧
      ∀ (I : Interpretation s) (η : TyEnv m)
        (ρ : Env I (fun i => (θ i).interp I.types η) Γ) (δ : Env I η Δ),
        (∀ {b} (v : Var Γ b), HEq (δ (r v)) (ρ v)) →
        HEq (denote I η δ u) (denote I (fun i => (θ i).interp I.types η) ρ t) := by
  induction t generalizing Δ with
  | var v =>
    refine ⟨.var (r v), ?_, fun _ _ _ _ h => h v⟩
    simp only [Term.erase, Raw.instantiateTypes, indices]
  | const c args =>
    rw [Ty.inst_inst]
    refine ⟨.const c (fun i => (args i).inst θ), ?_, ?_⟩
    · simp only [Term.erase, Raw.instantiateTypes, instantiate_list]; rfl
    · intro I η ρ δ _
      simp only [denote]
      refine (cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm)
      have same {σ τ : TyEnv c.val.scheme.params} (h : σ = τ) :
          HEq (I.value c σ) (I.value c τ) := by cases h; rfl
      exact same (funext fun i => Ty.interp_inst I.types η θ (args i))
  | app f x ihf ihx =>
    rename_i dom cod
    obtain ⟨f', hf, pf⟩ := ihf r indices
    obtain ⟨x', hx, px⟩ := ihx r indices
    refine ⟨.app f' x', ?_, ?_⟩
    · simp only [Term.erase, Raw.instantiateTypes, hf, hx]; rfl
    · intro I η ρ δ h
      simp only [denote]
      exact app_heq (Ty.interp_inst I.types η θ dom) (Ty.interp_inst I.types η θ cod)
        (pf I η ρ δ h) (px I η ρ δ h)
  | lam body ih =>
    rename_i dom ctx cod
    let up : ∀ {u}, Var (dom :: ctx) u → Var (dom.inst θ :: Δ) (u.inst θ)
      | _, .here => .here
      | _, .there v => .there (r v)
    obtain ⟨b, hb, pb⟩ := ih up (by
      intro u v
      cases v with
      | here => rfl
      | there v => exact congrArg Nat.succ (indices v))
    refine ⟨.lam b, ?_, ?_⟩
    · simp only [Term.erase, Raw.instantiateTypes, Ty.instantiate_erase, hb]; rfl
    · intro I η ρ δ h
      apply lam_heq (Ty.interp_inst I.types η θ dom) (Ty.interp_inst I.types η θ cod)
      intro x y hxy
      apply pb I η (Env.cons ρ y) (Env.cons δ x)
      intro u v
      cases v with
      | here => exact hxy
      | there v => exact h v

/-- A closed body can be specialized at the caller's types in any local
context. Its interpretation depends only on the supplied type arguments. -/
theorem Term.instantiateTypes_closed (t : Term s n [] a) (θ : Fin n → Ty s.types m) (Δ : Ctx s m) :
    ∃ u : Term s m Δ (a.inst θ),
      t.erase.instantiateTypes (List.ofFn fun i => (θ i).erase) = .ok u.erase ∧
      ∀ (I : Interpretation s) (η : TyEnv m) (δ : Env I η Δ),
        denote I η δ u = cast (Ty.interp_inst I.types η θ a).symm
          (denote I (fun i => (θ i).interp I.types η) Env.empty t) := by
  obtain ⟨u, hu, h⟩ := specialize (Δ := Δ) t θ (fun v => nomatch v) (fun v => nomatch v)
  refine ⟨u, hu, fun I η δ => eq_of_heq ?_⟩
  exact (h I η Env.empty δ (fun v => nomatch v)).trans (cast_heq _ _).symm

end Alaya
