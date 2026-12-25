import Alaya.Fact

/-! A small reflective strategy experiment. Domain views and search are untrusted.
The independent checker interprets a tree of obligations, without adding logical
connectives, holes or tactic state to Term. -/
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

/-- A conjunction of obligations at the meta level. -/
inductive Goal where
  | atom (target : Raw)
  | both (left right : Goal)
  deriving Repr

inductive Candidate where
  | useFact (id : Id)
  | pair (left right : Candidate)
  deriving Repr

variable {s : Signature} {I : Interpretation s}

inductive Solved (I : Interpretation s) : Goal → Type where
  | atom : Evidence I t → Solved I (.atom t)
  | both : Solved I l → Solved I r → Solved I (.both l r)

def check (db : List (Fact I)) (goal : Goal) (candidate : Candidate) :
    Result (Solved I goal) :=
  match goal, candidate with
  | .atom t, .useFact name => do return .atom (← replay db t name)
  | .both l r, .pair a b => do return .both (← check db l a) (← check db r b)
  | _, _ => .error .targetMismatch

abbrev Tactic := Goal → Option Candidate

def applyFact (id : Id) : Tactic
  | .atom _ => some (.useFact id)
  | _ => none

def whenSymbol (accept : SymbolView → Bool) (next : Tactic) : Tactic
  | .atom t => do
    guard (accept (← view t))
    next (.atom t)
  | _ => none

def first (choices : List Tactic) : Tactic := fun g => choices.findSome? (· g)

def allGoals (leaf : Tactic) : Tactic
  | .atom t => leaf (.atom t)
  | .both l r => do return .pair (← allGoals leaf l) (← allGoals leaf r)

def run (db : List (Fact I)) (tac : Tactic) (goal : Goal) :
    Option (Result (Solved I goal)) := (tac goal).map (check db goal)

end Alaya.Strategy
