import Alaya.Syntax.Substitution

/-! Executable, full β-reduction with an explicit step budget. -/

namespace Alaya

variable {s : Signature} {n : Nat} {Γ Δ : Ctx s n} {a b : Ty s.types n}

/-- One leftmost, outermost contraction, including under λ. -/
def Term.step {Γ : Ctx s n} {a : Ty s.types n} :
    Term s n Γ a → Option (Term s n Γ a)
  | .var _ | .const .. => none
  | .lam t => t.step.map Term.lam
  | .app (.lam body) x => some (body.beta x)
  | .app f x =>
    match f.step with
    | some f' => some (.app f' x)
    | none => x.step.map (Term.app f)

/-- A normal form or an intermediate term that can be reduced with a fresh budget. -/
inductive Reduction (s : Signature) (n : Nat) (Γ : Ctx s n) (a : Ty s.types n) where
  | normal (term : Term s n Γ a)
  | exhausted (residual : Term s n Γ a)

/-- Contract at most `fuel` redexes, checking for normal form even when the budget is zero. -/
def Term.normalize (t : Term s n Γ a) (fuel : Nat) : Reduction s n Γ a :=
  match t.step with
  | none => .normal t
  | some next =>
    match fuel with
    | 0 => .exhausted t
    | k + 1 => next.normalize k
termination_by fuel

/-- Extract the resulting term in either case. Only `.normal` guarantees normal form. -/
def Reduction.term : Reduction s n Γ a → Term s n Γ a
  | .normal t | .exhausted t => t

end Alaya
