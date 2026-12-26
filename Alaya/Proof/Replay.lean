import Alaya.Module.Fact
import Alaya.Typing.Checker
import Alaya.Proof.Certificate
import Alaya.Proof.Evidence

/-! Verify a client-supplied certificate against an independently supplied proposition. -/

namespace Alaya

variable {s : Signature} {I : Interpretation s}

/-- Check one closed target. The caller fixes the allowed facts and target
independently of the certificate. The facts determine the interpretation. -/
def replay (facts : List (Fact I)) (target : Raw) (certificate : Certificate) :
    Result (Evidence I target) := do
  s.validateIds
  let _ ← checkAs s 0 [] target .prop
  let .useFact id := certificate
  let [f] := facts.filter (·.id == id)
    | if facts.any (·.id == id) then throw (.conflict id) else throw (.unknownFact id)
  match f with
  | ⟨_, 0, statement, proof⟩ =>
    if h : statement.erase = target then return ⟨statement, h, proof Fin.elim0⟩
    else throw .targetMismatch
  | ⟨_, n+1, _, _⟩ => throw (.arity id (n+1) 0)

end Alaya
