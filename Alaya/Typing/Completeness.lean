import Alaya.Typing.Checker

/-! Completeness of checking for signatures with unique identifiers. -/

namespace Alaya

private theorem key_inj_of_nodup {α : Type} {key : α → Id} {xs : List α}
    (nodup : (List.map key xs).Nodup) {a b : α}
    (ha : a ∈ xs) (hb : b ∈ xs) (hk : key a = key b) : a = b := by
  obtain ⟨ia, hia, hiaeq⟩ := List.getElem_of_mem ha
  obtain ⟨ib, hib, hibe⟩ := List.getElem_of_mem hb
  have hkeys : (List.map key xs)[ia]'(by simpa using hia) =
      (List.map key xs)[ib]'(by simpa using hib) := by
    simp [hiaeq, hibe, hk]
  have hidx := (List.Nodup.getElem_inj nodup).mp hkeys
  rw [← hiaeq]
  rw [← hibe]
  congr 1

private theorem find?_some_of_mem {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (hx : x ∈ xs) (hp : p x = true) : (xs.find? p).isSome := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    by_cases h : p y = true
    · simp only [List.find?, h]; rfl
    · have hf : p y = false := by cases hy : p y <;> simp_all
      simp only [List.find?, hf]
      apply ih
      cases hx with
      | head => rw [hp] at hf; contradiction
      | tail htail => assumption

private theorem resolve_self {α : Type} {key : α → Id} {xs : List α}
    (nodup : (List.map key xs).Nodup) (c : {a // a ∈ xs}) :
    resolve key (key c.1) xs = some c := by
  let target : {a // a ∈ xs} := c
  have hmem : target ∈ xs.attach := List.mem_attach xs target
  have hmatch : (fun y : {a // a ∈ xs} => key y.1 == key c.1) target = true := by
    simp [target]
  have hs := find?_some_of_mem (p := fun y : {a // a ∈ xs} => key y.1 == key c.1) hmem hmatch
  unfold resolve
  simp only [Option.isSome_iff_exists] at hs
  obtain ⟨w, hw⟩ := hs
  have hpred : (key w.1 == key c.1) = true :=
    List.find?_some (p := fun y : {a // a ∈ xs} => key y.1 == key c.1) hw
  have hkey : key w.1 = key c.1 := beq_iff_eq.mp hpred
  have hwc : w = c := Subtype.ext (key_inj_of_nodup nodup w.2 c.2 hkey)
  rw [hwc] at hw
  exact hw

private theorem vectorOfList_ofFn {α : Type} (id : Id) :
    ∀ {k : Nat} (f : Fin k → α), vectorOfList id k (List.ofFn f) = .ok f
  | 0, f => by
    rw [List.ofFn_zero]
    change Except.ok Fin.elim0 = Except.ok f
    congr 1
    funext i
    exact Fin.elim0 i
  | k + 1, f => by
    rw [List.ofFn_succ]
    simp only [vectorOfList]
    split
    · apply congrArg Except.ok
      funext i
      rw [tabulate_eq]
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        change (f 0 :: List.ofFn fun i => f i.succ)[j.val + 1]'(by simp [List.length_ofFn]) = f j.succ
        rw [List.getElem_cons_succ]
        simp only [List.getElem_ofFn]
    · exfalso
      rename_i hh
      exact hh (by simp [List.length_ofFn])

private theorem rawArgs_check_ofFn {S : TypeSig} {n : Nat} :
    ∀ {k : Nat} (f : Fin k → RawTy) (g : Fin k → Ty S n),
      (∀ i, RawTy.checkUsing (TypeLookup.linear S) n (f i) = .ok (g i)) →
      RawArgs.checkUsing (TypeLookup.linear S) n ((List.ofFn f).foldr RawArgs.cons .nil) = .ok (List.ofFn g)
  | 0, f, g, _ => by
    rw [List.ofFn_zero, List.ofFn_zero]
    rfl
  | k + 1, f, g, h => by
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [List.foldr_cons]
    change (do
      let a ← RawTy.checkUsing (TypeLookup.linear S) n (f 0)
      let b ← RawArgs.checkUsing (TypeLookup.linear S) n (List.foldr RawArgs.cons .nil (List.ofFn fun i => f i.succ))
      pure (a :: b)) = .ok (g 0 :: List.ofFn fun i => g i.succ)
    rw [h 0, rawArgs_check_ofFn (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)]
    rfl

private theorem ty_check_erase {S : TypeSig} {n : Nat}
    (ids : (S.map TypeDecl.id).Nodup) (t : Ty S n) :
    RawTy.checkUsing (TypeLookup.linear S) n t.erase = .ok t := by
  induction t with
  | param i => simp [Ty.erase, RawTy.checkUsing, i.isLt]
  | prop => rfl
  | arr a b iha ihb =>
    simp only [Ty.erase, RawTy.checkUsing, iha, ihb]
    rfl
  | con c ts ih =>
    have hres : TypeLookup.linear S c.val.id = some c := resolve_self (key := TypeDecl.id) ids c
    simp only [Ty.erase, RawTy.con, RawTy.checkUsing, hres]
    have hargs := rawArgs_check_ofFn (fun i => (ts i).erase) ts ih
    simp only [hargs, vectorOfList_ofFn, bind, Except.bind, pure, Except.pure]

private theorem lookupVar_get {α : Type} {Γ : List α} {a : α}
    (v : Var Γ a) : lookupVar Γ v.index = some ⟨a, v⟩ := by
  induction v with
  | here => rfl
  | there v ih => simp [Var.index, lookupVar, ih]

private theorem list_mapM_check_erase {S : TypeSig} {n : Nat}
    (ids : (S.map TypeDecl.id).Nodup) :
    ∀ {k : Nat} (f : Fin k → Ty S n),
      (List.ofFn fun i => (f i).erase).mapM (RawTy.checkUsing (TypeLookup.linear S) n) = .ok (List.ofFn f)
  | 0, f => by
    rw [List.ofFn_zero]
    rfl
  | k + 1, f => by
    rw [List.ofFn_succ (f := fun i => (f i).erase), List.ofFn_succ (f := f)]
    simp only [List.mapM_cons]
    change (do let a ← RawTy.checkUsing (TypeLookup.linear S) n (f 0).erase
               let b ← (List.ofFn fun i => (f i.succ).erase).mapM (RawTy.checkUsing (TypeLookup.linear S) n)
               pure (a :: b)) = .ok (f 0 :: List.ofFn fun i => f i.succ)
    rw [ty_check_erase ids]
    rw [list_mapM_check_erase ids (fun i => f i.succ)]
    rfl

private theorem infer_erase {s : Signature} {n : Nat} {Γ : Ctx s n} {a : Ty s.types n}
    (types : (s.types.map TypeDecl.id).Nodup)
    (consts : (s.consts.map Decl.id).Nodup) (x : Term s n Γ a) :
    (Resolver.linear s).infer n Γ x.erase = .ok ⟨a, x⟩ := by
  induction x with
  | var v =>
    simp only [Term.erase, Resolver.infer]
    rw [lookupVar_get v]
    rfl
  | const c args =>
    simp only [Term.erase, Resolver.infer]
    have hres := resolve_self (key := Decl.id) consts c
    simp only [hres, Resolver.linear, list_mapM_check_erase types args, vectorOfList_ofFn,
      bind, Except.bind, pure, Except.pure]
  | app f y ihf ihy =>
    simp only [Term.erase, Resolver.infer]
    rw [ihf]
    rw [ihy]
    simp only [bind, Except.bind, pure, Except.pure]
    simp
  | lam body ih =>
    simp only [Term.erase, Resolver.infer]
    rw [show (Resolver.linear s).types = TypeLookup.linear s.types from rfl, ty_check_erase types]
    simp only [bind, Except.bind, pure, Except.pure]
    rw [ih]

/-- Under unambiguous IDs the erased syntax determines the typed term. -/
theorem Term.erase_injective {s : Signature} {n : Nat} {Γ : Ctx s n} {a : Ty s.types n}
    (types : (s.types.map TypeDecl.id).Nodup)
    (consts : (s.consts.map Decl.id).Nodup)
    {x y : Term s n Γ a} (h : x.erase = y.erase) : x = y := by
  have hx := infer_erase types consts x
  rw [h, infer_erase types consts y] at hx
  cases Except.ok.inj hx
  rfl

/-- Every typed term checks at its original type after erasure when both ID tables are unique. -/
theorem checker_complete {s : Signature} {n : Nat} {Γ : Ctx s n} {a : Ty s.types n}
    (types : (s.types.map TypeDecl.id).Nodup)
    (consts : (s.consts.map Decl.id).Nodup) (x : Term s n Γ a) :
    (checkAs s n Γ x.erase a).toOption.isSome := by
  have h := infer_erase types consts x
  unfold checkAs Resolver.checkAs Resolver.check
  rw [h]
  simp only [bind, Except.bind, pure, Except.pure]
  simp
  rfl

end Alaya
