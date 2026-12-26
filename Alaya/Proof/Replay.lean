import Alaya.Module.Fact
import Alaya.Typing.Checker
import Alaya.Proof.Certificate
import Alaya.Proof.Evidence

/-! Check a certificate using only the supplied facts and the requested goal. -/

namespace Alaya

variable {s : Signature} {I : Interpretation s}

/-- Check a single closed proposition against a unique monomorphic fact. -/
def replayFact (facts : List (Fact I)) (goal : Raw) (id : Id) : Result (Evidence I goal) := do
  s.validateIds
  let _ ← checkAs s 0 [] goal .prop
  let [f] := facts.filter (·.id == id)
    | if facts.any (·.id == id) then throw (.conflict id) else throw (.unknownConst id)
  match f with
  | ⟨_, 0, statement, proof⟩ =>
    if h : statement.erase = goal then return ⟨statement, h, proof Fin.elim0⟩
    else throw .targetMismatch
  | ⟨_, n+1, _, _⟩ => throw (.arity id (n+1) 0)

/-- Every leaf must match and both branches of a paired goal must succeed. -/
def replay (db : List (Fact I)) (goal : Goal) (candidate : Certificate) :
    Result (Solved I goal) :=
  match goal, candidate with
  | .atom t, .useFact name => do return .atom (← replayFact db t name)
  | .both l r, .pair a b => do return .both (← replay db l a) (← replay db r b)
  | _, _ => .error .targetMismatch

end Alaya
