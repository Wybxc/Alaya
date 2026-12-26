import Alaya.Module.Fact
import Alaya.Module.ValidRegistry
import Alaya.Proof.Certificate
import Alaya.Proof.Evidence

/-! Verify a client-supplied certificate against an independently supplied proposition. -/

namespace Alaya

variable {s : Signature} {I : Interpretation s}

/-- Facts are indexed separately from constants. Each fact carries its own proof. -/
structure FactIndex (I : Interpretation s) where
  facts : List (Fact I)
  index : IdIndex Fact.id facts

def FactIndex.build (facts : List (Fact I)) : Result (FactIndex I) := do
  return ⟨facts, ← IdIndex.build Fact.id facts⟩

def FactIndex.insert (db : FactIndex I) (f : Fact I) : Result (FactIndex I) :=
  match h : db.index.table[f.id]? with
  | some _ => .error (.conflict f.id)
  | none => .ok ⟨f :: db.facts, db.index.cons f h⟩

private def verifyReference (r : Resolver s) (findFact : Id → Result (Fact I))
    (target : Raw) (certificate : Certificate) : Result (Evidence I target) := do
  let _ ← r.checkAs 0 [] target .prop
  let .useFact id := certificate
  let f ← findFact id
  match f with
  | ⟨_, 0, statement, proof⟩ =>
    if h : statement.erase = target then return ⟨statement, h, proof Fin.elim0⟩
    else throw .targetMismatch
  | ⟨_, n+1, _, _⟩ => throw (.arity id (n+1) 0)

/-- Check one closed target. The caller fixes the allowed facts and target
independently of the certificate. The facts determine the interpretation. -/
def replay (facts : List (Fact I)) (target : Raw) (certificate : Certificate) :
    Result (Evidence I target) := do
  s.validateIds
  verifyReference (Resolver.linear s) (fun id =>
    match facts.filter (·.id == id) with
    | [f] => .ok f
    | [] => .error (.unknownFact id)
    | _ => .error (.conflict id)) target certificate

/-- Repeated replay against a fixed registry and allowed facts needs no table scans. -/
def replayWith {S : TypeSig} {M : TypeInterp S} (r : ValidRegistry M)
    (db : FactIndex r.interp) (target : Raw) (certificate : Certificate) :
    Result (Evidence r.interp target) :=
  verifyReference r.resolver (fun id =>
    match db.index.table[id]? with
    | some f => .ok f
    | none => .error (.unknownFact id)) target certificate

end Alaya
