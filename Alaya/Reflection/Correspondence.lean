import Alaya.Typing.Checker
import Alaya.Semantics.Denotation

/-! Evidence that a given raw expression denotes a particular Lean value.
This interface works with open terms and requires no elaborator or default library. -/

namespace Alaya

variable {s : Signature} {n : Nat} {Γ : Ctx s n}

/-- The erasure and denotation equations refer to the very same typed term. -/
structure Correspondence (I : Interpretation s) (η : TyEnv n) (ρ : Env I η Γ)
    (input : Raw) (ty : Ty s.types n) (value : ty.interp I.types η) where
  term : Term s n Γ ty
  faithful : term.erase = input
  denotes : denote I η ρ term = value

/-- A correspondence with no free variables or type parameters. -/
abbrev ClosedCorrespondence (I : Interpretation s) (input : Raw) (ty : Ty s.types 0)
    (value : ty.interp I.types Fin.elim0) :=
  Correspondence I Fin.elim0 Env.empty input ty value

namespace Correspondence

variable {I : Interpretation s} {η : TyEnv n} {ρ : Env I η Γ}
  {input : Raw} {ty : Ty s.types n} {value : ty.interp I.types η}

/-- Combine a successful check at a known type with a proof about its meaning. -/
def ofCheck (ok : (checkAs s n Γ input ty).toOption.isSome = true)
    (h : denote I η ρ (readTerm s n Γ input ty ok) = value) :
    Correspondence I η ρ input ty value :=
  ⟨_, erase_readTerm s n Γ input ty ok, h⟩

/-- Use the inferred type when a caller already has a checked term. -/
def ofChecked (c : Checked s n Γ input) {v : c.ty.interp I.types η}
    (h : denote I η ρ c.term = v) : Correspondence I η ρ input c.ty v :=
  ⟨c.term, c.faithful, h⟩

/-- Move proofs between a checked proposition and its Lean counterpart. -/
theorem iff {p : Prop} (c : Correspondence I η ρ input .prop p) :
    denote I η ρ c.term ↔ p := Iff.of_eq c.denotes

end Correspondence
end Alaya
