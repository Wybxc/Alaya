import Alaya.Language.IR

/-! Check the ordered edge targets independently of the planner's
construction of a derivation. The operator includes its type arguments.
No particular equality or order is assumed here. -/
namespace Alaya.Language.Calculation
open Alaya

inductive Path (r : Raw) : Raw → List Raw → Raw → Prop where
  | done (x) : Path r x [] x
  | step {x y z ps} : Path r y ps z → Path r x (.app (.app r x) y :: ps) z

def endpoint (r x : Raw) : List Raw → Option Raw
  | [] => some x
  | .app p y :: ps => if p = .app r x then endpoint r y ps else none
  | _ => none

theorem endpoint_iff (r x z : Raw) (ps : List Raw) :
    endpoint r x ps = some z ↔ Path r x ps z := by
  constructor
  · induction ps generalizing x with
    | nil =>
      intro h
      cases h
      exact .done _
    | cons p ps ih =>
      intro h
      cases p <;> simp only [endpoint] at h <;> try contradiction
      split at h
      · subst_vars
        exact .step (ih _ h)
      · contradiction
  · intro h
    induction h with
    | done => rfl
    | step _ ih => simp [endpoint, ih]

def check (goal : Raw) (ps : List Raw) : Bool :=
  match goal with
  | .app (.app (.const id ts) x) z =>
    !ps.isEmpty && decide (endpoint (.const id ts) x ps = some z)
  | _ => false

theorem check_iff (id : String) (ts : List RawTy) (x z : Raw) (ps : List Raw) :
    check (.app (.app (.const id ts) x) z) ps = true ↔
      ps ≠ [] ∧ Path (.const id ts) x ps z := by
  simp [check, endpoint_iff]

theorem append {r x y z : Raw} {ps qs : List Raw}
    (a : Path r x ps y) (b : Path r y qs z) : Path r x (ps ++ qs) z := by
  induction a with
  | done => exact b
  | step _ ih => exact .step (ih b)

/-- Semantic composition conditional on the individual lines and the
specific relation's transitivity. The empty path grants no reflexivity. -/
theorem compose {r x z : Raw} {ps : List Raw} (R : Raw → Raw → Prop)
    (join : ∀ a b c, R a b → R b c → R a c)
    (p : Path r x ps z) (ne : ps ≠ [])
    (lines : ∀ a b, Raw.app (.app r a) b ∈ ps → R a b) : R x z := by
  induction p with
  | done => contradiction
  | @step x y z ps tail ih =>
    have first : R x y := lines _ _ (.head _)
    by_cases h : ps = []
    · subst ps
      cases tail
      exact first
    · exact join x y z first (ih h fun a b m => lines a b (.tail _ m))

theorem replace {r w x y z : Raw} {left right before after : List Raw}
    (a : Path r w left x) (c : Path r y right z)
    (b : Path r x before y) (b' : Path r x after y) :
    Path r w (left ++ before ++ right) z ∧ Path r w (left ++ after ++ right) z :=
  ⟨append (append a b) c, append (append a b') c⟩

run_meta Alaya.Language.audit [``endpoint_iff, ``check_iff, ``append, ``compose, ``replace]
#print axioms check_iff
#print axioms replace

end Alaya.Language.Calculation
