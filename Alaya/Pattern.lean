import Alaya.Transform

/-! One-way matching. Pattern holes live outside the object language.
They are always solved in the caller's context, never the pattern's binders. -/
namespace Alaya

def Raw.shift (byN cutoff : Nat) : Raw → Raw
  | .var i => .var (if i < cutoff then i else i + byN)
  | .const c ts => .const c ts
  | .app f x => .app (f.shift byN cutoff) (x.shift byN cutoff)
  | .lam a body => .lam a (body.shift byN (cutoff+1))

def Raw.lower (byN cutoff : Nat) : Raw → Option Raw
  | .var i =>
    if i < cutoff then some (.var i)
    else if cutoff + byN ≤ i then some (.var (i - byN))
    else none
  | .const c ts => some (.const c ts)
  | .app f x => do return .app (← f.lower byN cutoff) (← x.lower byN cutoff)
  | .lam a body => do return .lam a (← body.lower byN (cutoff+1))

inductive Pattern where
  | hole (slot : Nat)
  | exactTerm (raw : Raw)
  | app (fn arg : Pattern)
  | lam (dom : RawTy) (body : Pattern)
  deriving Repr

inductive MatchError where
  | illTyped (reason : Error)
  | badHole (slot : Nat)
  | escapesBinder (slot depth : Nat)
  | inconsistent (slot : Nat)
  | shape
  | reconstruction
  deriving Repr, BEq

variable {s : Signature} {n : Nat} {Γ : Ctx s n}

abbrev Solutions (s : Signature) (n : Nat) (Γ : Ctx s n) :=
  List (Nat × Inferred s n Γ)

def Solutions.get (σ : Solutions s n Γ) (slot : Nat) : Option Raw :=
  (σ.lookup slot).map fun entry => entry.2.erase

def Pattern.fill (σ : Solutions s n Γ) (depth : Nat) : Pattern → Option Raw
  | .hole u => (Solutions.get σ u).map (Raw.shift depth 0)
  | .exactTerm t => some t
  | .app f x => do return .app (← f.fill σ depth) (← x.fill σ depth)
  | .lam a b => do return .lam a (← b.fill σ (depth + 1))

private def solve (holes : List (Ty s.types n)) (depth : Nat)
    (σ : Solutions s n Γ) : Pattern → Raw → Except MatchError (Solutions s n Γ)
  | .hole u, t => do
    let some expected := holes[u]? | throw (.badHole u)
    let some candidate := t.lower depth 0 | throw (.escapesBinder u depth)
    if let some old := Solutions.get σ u then
      if old = candidate then return σ else throw (.inconsistent u)
    let checked ← (checkAs s n Γ candidate expected).mapError MatchError.illTyped
    return (u, ⟨expected, checked.val⟩) :: σ
  | .exactTerm a, t => if a = t then .ok σ else .error .shape
  | .lam a b, .lam a' t => if a = a' then solve holes (depth + 1) σ b t else .error .shape
  | .app f x, .app g y => do solve holes depth (← solve holes depth σ f g) x y
  | _, _ => .error .shape

structure Match (s : Signature) (n : Nat) (Γ : Ctx s n) (p : Pattern) (input : Raw) where
  checked : Checked s n Γ input
  solutions : Solutions s n Γ
  reconstructs : p.fill solutions 0 = some input

def Pattern.run (s : Signature) (n : Nat) (Γ : Ctx s n) (holes : List (Ty s.types n))
    (p : Pattern) (input : Raw) : Except MatchError (Match s n Γ p input) := do
  let c ← (check s n Γ input).mapError MatchError.illTyped
  let σ ← solve holes 0 ([] : Solutions s n Γ) p input
  if h : p.fill σ 0 = some input then return ⟨c, σ, h⟩
  else throw .reconstruction

theorem lower_shift (x : Raw) (k d : Nat) : (x.shift k d).lower k d = some x := by
  induction x generalizing d with
  | var i =>
    simp only [Raw.shift, Raw.lower]
    split <;> simp_all <;> omega
  | const c ts => rfl
  | app f t ihf iht =>
    simp [Raw.shift, Raw.lower, ihf, iht]
  | lam a b ih =>
    simp [Raw.shift, Raw.lower, ih]

theorem lower_exact (x y : Raw) (k d : Nat) (h : x.lower k d = some y) :
    y.shift k d = x := by
  induction x generalizing y d with
  | var i =>
    simp only [Raw.lower] at h
    split at h
    · rename_i hlt
      simp only [Option.some.injEq] at h
      subst y
      simp [Raw.shift, hlt]
    · rename_i hge
      split at h
      · rename_i hle
        simp only [Option.some.injEq] at h
        subst y
        have hdiff : d + k ≤ i := hle
        have hle' : d + k ≤ i := hle
        have hnot : ¬ (i - k < d) := by omega
        simp only [Raw.shift, hnot, ↓reduceIte]
        congr 1
        exact Nat.sub_add_cancel (by omega)
      · contradiction
  | const c ts =>
    unfold Raw.lower at h
    simp only [Option.some.injEq] at h
    subst y
    rfl
  | app f t ihf iht =>
    unfold Raw.lower at h
    by_cases hf : (f.lower k d).isSome
    · obtain ⟨u, hu⟩ : ∃ u, f.lower k d = some u := Option.isSome_iff_exists.mp hf
      by_cases ht : (t.lower k d).isSome
      · obtain ⟨v, hv⟩ : ∃ v, t.lower k d = some v := Option.isSome_iff_exists.mp ht
        simp [hu, hv] at h
        subst y
        simp [Raw.shift, ihf u d hu, iht v d hv]
      · have : t.lower k d = none := Option.not_isSome_iff_eq_none.mp ht
        simp [hu, this] at h
    · have : f.lower k d = none := Option.not_isSome_iff_eq_none.mp hf
      simp [this] at h
  | lam a b ih =>
    unfold Raw.lower at h
    cases hb : b.lower k (d+1) with
    | none => simp [hb] at h
    | some v =>
      simp [hb] at h
      subst y
      simp [Raw.shift, ih v (d+1) hb]

private theorem solve_mem (holes : List (Ty s.types n)) (p : Pattern) :
    ∀ {Γ : Ctx s n} (depth : Nat) (σ : Solutions s n Γ) (input : Raw) (σ' : Solutions s n Γ),
      solve holes depth σ p input = .ok σ' →
      (∀ e : Nat × Inferred s n Γ, e ∈ σ → holes[e.1]? = some e.2.1) →
        ∀ e : Nat × Inferred s n Γ, e ∈ σ' → holes[e.1]? = some e.2.1 := by
  induction p using Pattern.rec with
  | hole u =>
    intro Γ depth σ input σ' h hσ
    unfold solve at h
    split at h <;> try simp_all
    rename_i expected hu
    split at h <;> try simp_all
    rename_i candidate hl
    cases old : Solutions.get σ u with
    | some previous =>
      simp only [old] at h
      by_cases same : previous = candidate
      · simp only [same, ↓reduceIte] at h
        cases h
        exact hσ
      · simp only [same, ↓reduceIte] at h
        cases h
    | none =>
      simp only [old] at h
      cases hc : checkAs s n Γ candidate expected with
      | error err =>
        simp only [hc] at h
        cases h
      | ok checked =>
        simp only [hc] at h
        cases h
        simp only [List.mem_cons] at *
        intro a b he
        rcases he with h | he
        · injection h with ha hb
          subst a
          subst b
          exact hu
        · exact hσ a b he
  | exactTerm a =>
    intro Γ depth σ input σ' h hσ
    unfold solve at h
    split at h
    · cases h
      assumption
    · simp at h
  | app fn arg ihfn iharg =>
    intro Γ depth σ input σ' h hσ
    unfold solve at h
    split at h
    all_goals simp_all
    · rename_i f g x y hpair
      have hfn : fn = f := hpair.1
      have harg : arg = g := hpair.2
      subst fn
      subst arg
      change (Except.bind (solve holes depth σ f x)
        (fun σ₁ => solve holes depth σ₁ g y)) = .ok σ' at h
      cases hf : solve holes depth σ f x with
      | error err =>
        rw [hf] at h
        have hbad := h
        change (Except.error (ε := MatchError) err).bind _ = .ok σ' at hbad
        rw [Except.bind] at hbad
        cases hbad
      | ok σ₁ =>
        rw [hf] at h
        have hdo := h
        change (Except.ok (ε := MatchError) σ₁).bind
          (fun σ₂ => solve holes depth σ₂ g y) = .ok σ' at hdo
        rw [Except.bind] at hdo
        have hσ₁ := ihfn depth σ x σ₁ hf hσ
        intro a b he
        exact iharg depth σ₁ y σ' hdo hσ₁ a b he

  | lam dom body ih =>
    intro Γ depth σ input σ' h hσ
    unfold solve at h
    split at h
    all_goals simp_all
    · rename_i pat heq
      have hdom := heq.1
      have hbody := heq.2
      subst dom
      subst body
      -- Split on the actual type equality currently in `h`, and conditionally use the IH.
      split at h
      · rename_i hmatch
        intro a b hb
        exact ih (depth + 1) σ pat σ' h hσ a b hb
      · rename_i hne
        cases h


theorem match_types (holes : List (Ty s.types n)) (p : Pattern) (raw : Raw)
    (m : Match s n Γ p raw) (ok : Pattern.run s n Γ holes p raw = .ok m) :
    ∀ e ∈ m.solutions, holes[e.1]? = some e.2.1 := by
  unfold Pattern.run at ok
  cases hc : check s n Γ raw with
  | error err =>
    rw [hc] at ok
    change (Except.bind (Except.error (α := Checked s n Γ raw) (MatchError.illTyped err))
      (fun c => solve holes 0 [] p raw >>= fun σ =>
        if h : Pattern.fill σ 0 p = some raw then Except.ok { checked := c, solutions := σ, reconstructs := h }
        else throw MatchError.reconstruction)) = _ at ok
    rw [Except.bind] at ok
    cases ok
  | ok checked =>
    rw [hc] at ok
    have hok := ok
    simp only [Except.mapError, pure, Except.pure] at hok
    cases hs : solve holes 0 [] p raw with
    | error err =>
      exfalso
      rw [hs] at hok
      change (Except.bind (Except.ok (ε := MatchError) checked)
        (fun c => Except.bind (Except.error (ε := MatchError) err)
          (fun σ' => if h : Pattern.fill σ' 0 p = some raw then
            Except.ok { checked := c, solutions := σ', reconstructs := h }
          else throw MatchError.reconstruction))) = Except.ok m at hok
      rw [Except.bind] at hok
      rw [Except.bind] at hok
      cases hok
    | ok σ =>
      rw [hs] at hok
      change (Except.bind (Except.ok (ε := MatchError) checked)
        (fun c => Except.bind (Except.ok (ε := MatchError) σ)
          (fun σ' => if h : Pattern.fill σ' 0 p = some raw then
            Except.ok { checked := c, solutions := σ', reconstructs := h }
          else throw MatchError.reconstruction))) = Except.ok m at hok
      rw [Except.bind] at hok
      rw [Except.bind] at hok
      split at hok
      · simp only [Except.ok.injEq] at hok
        subst m
        exact solve_mem holes p 0 [] raw σ hs (by simp)
      · simp [throw] at hok

end Alaya
