import Alaya.Language.Signature

/-! Binder-safe mathematical argument recovery. A slot observed under
n additional object binders must come from the caller's scope. The
checker still consumes a completely instantiated application. -/
namespace Alaya.Language.Recovery
open Alaya Alaya.Proof

def lower (n k : Nat) : Raw → Option Raw
  | .var i => if i < k then some (.var i)
    else if i - k < n then none else some (.var (i - n))
  | .const id ts => some (.const id ts)
  | .app f x => return .app (← lower n k f) (← lower n k x)
  | .lam a b => return .lam a (← lower n (k+1) b)

theorem lower_shift (n k : Nat) (t : Raw) : lower n k (shift n k t) = some t := by
  induction t generalizing k with
  | var i =>
    by_cases hi : i < k
    · simp [shift, lower, hi]
    · simp [shift, lower, hi, show ¬ i + n < k by omega, show ¬ i + n - k < n by omega]
  | const => rfl
  | app f x ih ix => simp [shift, lower, ih, ix]
  | lam a b ih => simp [shift, lower, ih]

theorem shift_lower (n k : Nat) {t u : Raw} (ok : lower n k t = some u) :
    shift n k u = t := by
  induction t generalizing k u with
  | var i =>
    simp only [lower] at ok
    split at ok
    · cases ok
      simp [shift, *]
    · split at ok
      · contradiction
      · cases ok
        simp only [shift, Raw.var.injEq]
        split <;> omega
  | const => simp only [lower, Option.some.injEq] at ok; subst u; rfl
  | app f x ih ix =>
    cases hf : lower n k f with
    | none => simp [lower, hf] at ok
    | some g =>
      cases hx : lower n k x with
      | none => simp [lower, hf, hx] at ok
      | some y =>
        simp [lower, hf, hx] at ok
        subst u
        rw [shift, ih _ hf, ix _ hx]
  | lam a b ih =>
    cases hb : lower n (k+1) b with
    | none => simp [lower, hb] at ok
    | some c =>
      simp [lower, hb] at ok
      subst u
      rw [shift, ih _ hb]

theorem lower_iff (n k : Nat) (t u : Raw) :
    lower n k t = some u ↔ shift n k u = t :=
  ⟨shift_lower n k, fun e => e ▸ lower_shift n k u⟩

/-- Repeated occurrences may sit at different binder depths. The first
one determines the only possible solution. -/
def fits (u : Raw) (eqs : List (Nat × Raw)) : Prop :=
  ∀ e ∈ eqs, shift e.1 0 u = e.2

theorem unique (n : Nat) (t : Raw) (es : List (Nat × Raw)) {x y : Raw}
    (hx : fits x ((n, t) :: es)) (hy : fits y ((n, t) :: es)) : x = y := by
  have a := (lower_iff n 0 t x).mpr (hx _ (.head _))
  have b := (lower_iff n 0 t y).mpr (hy _ (.head _))
  exact Option.some.inj (a.symm.trans b)

theorem no_escape (n i : Nat) (bound : i < n) (es : List (Nat × Raw)) :
    ¬ ∃ x, fits x ((n, .var i) :: es) := by
  rintro ⟨x, h⟩
  have a := (lower_iff n 0 (.var i) x).mpr (h _ (.head _))
  simp [lower, bound] at a

run_meta Alaya.Language.audit [``lower_shift, ``shift_lower, ``lower_iff, ``unique, ``no_escape]
#print axioms unique
#print axioms no_escape

end Alaya.Language.Recovery
