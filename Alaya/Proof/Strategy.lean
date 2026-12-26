import Alaya.Proof.Replay

/-! Search procedures inspect raw terms and propose certificates for independent replay. -/

namespace Alaya.Strategy

/-- Left-associated application, viewed in argument order. -/
def spine (args : List Raw := []) : Raw → Raw × List Raw
  | .app f x => spine (x :: args) f
  | head => (head, args)

structure SymbolView where
  id : Id
  params : List RawTy
  args : List Raw

def view (t : Raw) : Option SymbolView :=
  match spine [] t with
  | (.const id params, args) => some ⟨id, params, args⟩
  | _ => none

variable {s : Signature} {I : Interpretation s}

/-- Search may decline a goal or return an unchecked certificate. -/
abbrev Tactic := Goal → Option Certificate

def applyFact (id : Id) : Tactic
  | .atom _ => some (.useFact id)
  | _ => none

def whenSymbol (accept : SymbolView → Bool) (next : Tactic) : Tactic
  | .atom t => do
    guard (accept (← view t))
    next (.atom t)
  | _ => none

/-- Take the first proposal, before checking it. -/
def first (choices : List Tactic) : Tactic := fun g => choices.findSome? (· g)

def allGoals (leaf : Tactic) : Tactic
  | .atom t => leaf (.atom t)
  | .both l r => do return .pair (← allGoals leaf l) (← allGoals leaf r)

/-- Return `none` for no proposal, or the result of independently checking the proposal. -/
def run (db : List (Fact I)) (tac : Tactic) (goal : Goal) :
    Option (Result (Solved I goal)) := (tac goal).map (replay db goal)

end Alaya.Strategy
