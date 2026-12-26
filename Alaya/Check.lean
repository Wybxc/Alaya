import Alaya.Term

/-! Untrusted syntax → checked syntax. The public result carries its round-trip law. -/
namespace Alaya

mutual
inductive RawTy where
  | param (index : Nat)
  | ctor (id : Id) (args : RawArgs)
  | prop
  | arr (dom cod : RawTy)
  deriving Repr, DecidableEq, BEq
inductive RawArgs where
  | nil
  | cons (head : RawTy) (tail : RawArgs)
  deriving Repr, DecidableEq, BEq
end

def RawTy.con (id : Id) (args : List RawTy := []) : RawTy :=
  .ctor id (args.foldr RawArgs.cons .nil)

def RawArgs.list : RawArgs → List RawTy
  | .nil => []
  | .cons a as => a :: as.list

inductive Raw where
  | var (index : Nat)
  | const (id : Id) (args : List RawTy := [])
  | app (fn arg : Raw)
  | lam (dom : RawTy) (body : Raw)
  deriving Repr, DecidableEq, BEq

def Raw.letE (dom : RawTy) (x body : Raw) : Raw := .app (.lam dom body) x

inductive Error where
  | unbound (index : Nat)
  | typeParam (index bound : Nat)
  | unknownType (id : Id)
  | unknownConst (id : Id)
  | arity (id : Id) (expected actual : Nat)
  | notFunction (actual : RawTy)
  | mismatch (expected actual : RawTy)
  | conflict (id : Id)
  | badNative (id : Id)
  | targetMismatch
  | roundTrip
  deriving Repr, DecidableEq, BEq

abbrev Result := Except Error

def resolve {α : Type} (key : α → Id) (id : Id) (xs : List α) : Option {x // x ∈ xs} :=
  xs.attach.find? (fun x => key x.val == id)

def vectorOfList {α : Type} (id : Id) (k : Nat) (xs : List α) : Result (Fin k → α) :=
  match k, xs with
  | 0, [] => .ok Fin.elim0
  | k, xs =>
    if h : xs.length = k then .ok (tabulate _ (fun i => xs.get (i.cast h.symm)))
    else .error (.arity id k xs.length)

mutual
def RawTy.check (S : TypeSig) (n : Nat) : RawTy → Result (Ty S n)
  | .prop => .ok .prop
  | .param i => if h : i < n then .ok (.param ⟨i, h⟩) else .error (.typeParam i n)
  | .arr a b => do return .arr (← a.check S n) (← b.check S n)
  | .ctor id args => do
    let some c := resolve TypeDecl.id id S | throw (.unknownType id)
    return .con c (← vectorOfList id c.val.arity (← args.check S n))
def RawArgs.check (S : TypeSig) (n : Nat) : RawArgs → Result (List (Ty S n))
  | .nil => .ok []
  | .cons a as => do return (← a.check S n) :: (← as.check S n)
end

def Ty.erase {S : TypeSig} {n : Nat} : Ty S n → RawTy
  | .param i => .param i
  | .prop => .prop
  | .arr a b => .arr a.erase b.erase
  | .con c ts => .con c.val.id (List.ofFn fun i => (ts i).erase)

variable {s : Signature} {n : Nat}

def Term.erase {Γ : Ctx s n} {a : Ty s.types n} : Term s n Γ a → Raw
  | .var v => .var v.index
  | .const c args => .const c.val.id (List.ofFn fun i => (args i).erase)
  | .app f x => .app f.erase x.erase
  | .lam (a := dom) body => .lam dom.erase body.erase

def lookupVar {α : Type} (Γ : List α) (i : Nat) : Option (Σ a, Var Γ a) :=
  match Γ, i with
  | [], _ => none
  | a :: _, 0 => some ⟨a, .here⟩
  | _ :: Δ, j+1 => (lookupVar Δ j).map fun ⟨a, v⟩ => ⟨a, .there v⟩

abbrev Inferred (s : Signature) (n : Nat) (Γ : Ctx s n) := Σ a, Term s n Γ a

def infer (s : Signature) (n : Nat) (Γ : Ctx s n) : Raw → Result (Inferred s n Γ)
  | .var i => do
    let some ⟨a, v⟩ := lookupVar Γ i | throw (.unbound i)
    return ⟨a, .var v⟩
  | .const id args => do
    let some c := resolve Decl.id id s.consts | throw (.unknownConst id)
    let ts ← args.mapM (RawTy.check s.types n)
    let θ ← vectorOfList id c.val.scheme.params ts
    return ⟨_, .const c θ⟩
  | .app f x => do
    let ⟨t, f'⟩ ← infer s n Γ f
    match t, f' with
    | .arr a b, fn =>
      let ⟨u, arg⟩ ← infer s n Γ x
      if h : u = a then return ⟨b, .app fn (h ▸ arg)⟩
      else throw (.mismatch a.erase u.erase)
    | other, _ => throw (.notFunction other.erase)
  | .lam dom body => do
    let a ← dom.check s.types n
    let ⟨b, t⟩ ← infer s n (a :: Γ) body
    return ⟨.arr a b, .lam t⟩

structure Checked (s : Signature) (n : Nat) (Γ : Ctx s n) (input : Raw) where
  ty : Ty s.types n
  term : Term s n Γ ty
  faithful : term.erase = input

def check (s : Signature) (n : Nat) (Γ : Ctx s n) (input : Raw) :
    Result (Checked s n Γ input) := do
  let ⟨ty, term⟩ ← infer s n Γ input
  if h : term.erase = input then return ⟨ty, term, h⟩
  else throw .roundTrip

def checkAs (s : Signature) (n : Nat) (Γ : Ctx s n) (input : Raw) (ty : Ty s.types n) :
    Result {t : Term s n Γ ty // t.erase = input} := do
  let ⟨a, t, h⟩ ← check s n Γ input
  if e : a = ty then
    return e ▸ (⟨t, h⟩ : {u : Term s n Γ a // u.erase = input})
  else throw (.mismatch ty.erase a.erase)

def typeOf (s : Signature) (input : Raw) : Result RawTy := do
  return (← check s 0 [] input).ty.erase

end Alaya

namespace Alaya

/-- Extract only on evidence of a successful check. No fallback term or panic. -/
def readTerm (s : Signature) (n : Nat) (Γ : Ctx s n) (raw : Raw) (a : Ty s.types n)
    (ok : (checkAs s n Γ raw a).toOption.isSome = true := by rfl) : Term s n Γ a :=
  ((checkAs s n Γ raw a).toOption.get ok).val

theorem erase_readTerm (s : Signature) (n : Nat) (Γ : Ctx s n) (raw : Raw) (a : Ty s.types n)
    (ok : (checkAs s n Γ raw a).toOption.isSome = true) :
    (readTerm s n Γ raw a ok).erase = raw :=
  ((checkAs s n Γ raw a).toOption.get ok).property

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
      (∀ i, RawTy.check S n (f i) = .ok (g i)) →
      RawArgs.check S n ((List.ofFn f).foldr RawArgs.cons .nil) = .ok (List.ofFn g)
  | 0, f, g, _ => by
    rw [List.ofFn_zero, List.ofFn_zero]
    rfl
  | k + 1, f, g, h => by
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [List.foldr_cons]
    change (do
      let a ← RawTy.check S n (f 0)
      let b ← RawArgs.check S n (List.foldr RawArgs.cons .nil (List.ofFn fun i => f i.succ))
      pure (a :: b)) = .ok (g 0 :: List.ofFn fun i => g i.succ)
    rw [h 0, rawArgs_check_ofFn (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)]
    rfl

private theorem ty_check_erase {S : TypeSig} {n : Nat}
    (ids : (S.map TypeDecl.id).Nodup) (t : Ty S n) :
    RawTy.check S n t.erase = .ok t := by
  induction t with
  | param i => simp [Ty.erase, RawTy.check, i.isLt]
  | prop => rfl
  | arr a b iha ihb =>
    simp only [Ty.erase, RawTy.check, iha, ihb]
    rfl
  | con c ts ih =>
    have hres := resolve_self (key := TypeDecl.id) ids c
    simp only [Ty.erase, RawTy.con, RawTy.check, hres]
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
      (List.ofFn fun i => (f i).erase).mapM (RawTy.check S n) = .ok (List.ofFn f)
  | 0, f => by
    rw [List.ofFn_zero]
    rfl
  | k + 1, f => by
    rw [List.ofFn_succ (f := fun i => (f i).erase), List.ofFn_succ (f := f)]
    simp only [List.mapM_cons]
    change (do let a ← RawTy.check S n (f 0).erase
               let b ← (List.ofFn fun i => (f i.succ).erase).mapM (RawTy.check S n)
               pure (a :: b)) = .ok (f 0 :: List.ofFn fun i => f i.succ)
    rw [ty_check_erase ids]
    rw [list_mapM_check_erase ids (fun i => f i.succ)]
    rfl

private theorem infer_erase {s : Signature} {n : Nat} {Γ : Ctx s n} {a : Ty s.types n}
    (types : (s.types.map TypeDecl.id).Nodup)
    (consts : (s.consts.map Decl.id).Nodup) (x : Term s n Γ a) :
    infer s n Γ x.erase = .ok ⟨a, x⟩ := by
  induction x with
  | var v =>
    simp only [Term.erase, infer]
    rw [lookupVar_get v]
    rfl
  | const c args =>
    simp only [Term.erase, infer]
    have hres := resolve_self (key := Decl.id) consts c
    simp only [hres, list_mapM_check_erase types args, vectorOfList_ofFn,
      bind, Except.bind, pure, Except.pure]
  | app f y ihf ihy =>
    simp only [Term.erase, infer]
    rw [ihf]
    rw [ihy]
    simp only [bind, Except.bind, pure, Except.pure]
    simp
  | lam body ih =>
    simp only [Term.erase, infer]
    rw [ty_check_erase types]
    simp only [bind, Except.bind, pure, Except.pure]
    rw [ih]

theorem checker_complete {s : Signature} {n : Nat} {Γ : Ctx s n} {a : Ty s.types n}
    (types : (s.types.map TypeDecl.id).Nodup)
    (consts : (s.consts.map Decl.id).Nodup) (x : Term s n Γ a) :
    (checkAs s n Γ x.erase a).toOption.isSome := by
  have h := infer_erase types consts x
  unfold checkAs check
  rw [h]
  simp only [bind, Except.bind, pure, Except.pure]
  simp
  rfl

end Alaya
