import Alaya.Link

namespace Alaya
variable {s t : Signature} {I : Interpretation s} {J : Interpretation t}

/-- Transport a proof to a larger type universe of declarations. This depends
on general interpretation preservation, which is still open. -/
def Fact.lift (e : Embedding s t) (hc : Compatible e I J) (f : Fact I) : Fact J where
  id := f.id
  params := f.params
  statement := f.statement.lift e
  proof η := by
    have h := denote_lift e I J hc η (Env.empty (I := I) (η := η))
      (Env.empty (I := J) (η := η)) (fun v => nomatch v) f.statement
    exact Eq.mpr h (f.proof η)

set_option genSizeOf false in
/-- Replay a named, closed theorem against an independently supplied goal.
The candidate is only an ID. No user-defined axiom constructor is provided. -/
structure Evidence (I : Interpretation s) (goal : Raw) where
  statement : Term s 0 [] .prop
  faithful : statement.erase = goal
  proof : closed I statement

def replay (facts : List (Fact I)) (goal : Raw) (id : Id) : Result (Evidence I goal) := do
  let _ ← checkAs s 0 [] goal .prop
  let [f] := facts.filter (·.id == id)
    | if facts.any (·.id == id) then throw (.conflict id) else throw (.unknownConst id)
  match f with
  | ⟨_, 0, statement, proof⟩ =>
    if h : statement.erase = goal then return ⟨statement, h, proof Fin.elim0⟩
    else throw .targetMismatch
  | ⟨_, n+1, _, _⟩ => throw (.arity id (n+1) 0)

end Alaya
