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

theorem match_types (holes : List (Ty s.types n)) (p : Pattern) (raw : Raw)
    (m : Match s n Γ p raw) (ok : Pattern.run s n Γ holes p raw = .ok m) :
    ∀ e ∈ m.solutions, holes[e.1]? = some e.2.1 := by
  sorry

end Alaya
