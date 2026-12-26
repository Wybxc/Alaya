import Alaya.Syntax.Term

/-! Structural inclusions of signatures preserve the erasure of terms. -/

namespace Alaya

variable {S T : TypeSig} {n : Nat}

/-- Extend the constant table while keeping a common table of type constructors. -/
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

def Decl.lift (h : S ⊆ T) (d : Decl S) : Decl T :=
  ⟨d.id, d.name, d.native, d.scheme.params, d.scheme.body.lift h⟩

/-- An inclusion of both type constructors and constants. -/
structure Embedding (s t : Signature) where
  types : s.types ⊆ t.types
  decls : ∀ c : ConstKey s, c.val.lift types ∈ t.consts

def Var.map {α β : Type} (f : α → β) {Γ : List α} {a : α} :
    Var Γ a → Var (Γ.map f) (f a)
  | .here => .here
  | .there v => .there (v.map f)

variable {s t : Signature}

/-- Move a term and its context along a signature embedding. -/
def Term.lift (e : Embedding s t) {Γ : Ctx s n} {a : Ty s.types n} :
    Term s n Γ a → Term t n (Γ.map (Ty.lift e.types)) (a.lift e.types)
  | .var v => .var (v.map (Ty.lift e.types))
  | .const c args =>
    (Ty.lift_inst e.types args c.val.scheme.body).symm ▸
      (Term.const (s := t) (Γ := Γ.map (Ty.lift e.types))
        ⟨c.val.lift e.types, e.decls c⟩ fun i => (args i).lift e.types)
  | .app f x => .app (f.lift e) (x.lift e)
  | .lam b => .lam (b.lift e)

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

end Alaya
