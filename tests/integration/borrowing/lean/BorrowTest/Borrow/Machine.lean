import LifetimeLogic
import BorrowTest.Borrow.Interface

/-! A region is one invocation's input reborrow of an exclusive pair.
The parent loan ends on return of the last field loan. A later reborrow
of the caller's pair uses a new generation. -/
namespace BorrowTest.Borrow

export LifetimeLogic (Region Name Frames record Fresh)
abbrev Phase := LifetimeLogic.Phase Side

structure State where
  region : Region
  mem : Pair
  phase : Phase
  next : Nat := 1
  resolved : Nat → Option Int := fun _ => none

def init (k : Region) (p : Pair) : State := ⟨k, p, .parent, 1, fun _ => none⟩

def loan (k : Region) (p : Pair) (i : Side) : State :=
  { init k p with phase := .field i .primary }

def store (p : Pair) (i : Side) (value : Int) : Pair :=
  match i with
  | .left => (value, p.2)
  | .right => (p.1, value)

inductive Fault where
  | unauthorized | suspended | alreadyReturned | unresolved | overflow
  | dangling | readOnly | outOfBounds | misaligned | wrongField
  deriving DecidableEq, Repr

inductive Action where
  | write (value : Int)
  | reborrow
  | release
  deriving Repr

/-- Transitions use only the current value and active permission. They
cannot inspect a predicted final value. -/
def act (s : State) (i : Side) (stack : Frames) : Action → Except Fault State
  | .write z =>
    if -2147483648 ≤ z ∧ z ≤ 2147483647 then .ok {s with mem := store s.mem i z}
    else .error .overflow
  | .reborrow => .ok {s with
      phase := .field i (.nested s.next stack)
      next := s.next + 1}
  | .release =>
    let nextPhase := match stack with
      | .primary => LifetimeLogic.Phase.sealed
      | .nested _ parent => .field i parent
    .ok {s with
      phase := nextPhase
      resolved := record s.resolved stack.top (get s.mem i)}

def step (s : State) (γ : Name) (a : Action) : Except Fault State :=
  match s.phase with
  | .parent => .error .unauthorized
  | .sealed => .error .alreadyReturned
  | .field i stack =>
    if γ = .field s.region stack.top then act s i stack a
    else .error .suspended

def readCurrent (s : State) (γ : Name) : Except Fault Int :=
  match s.phase with
  | .field i stack =>
    if γ = .field s.region stack.top then .ok (get s.mem i) else .error .suspended
  | _ => .error .unauthorized

inductive Snapshot where
  | pair (value : Pair)
  | scalar (value : Int)
  deriving DecidableEq, Repr

abbrev Finals := Name → Option Snapshot

def valuation (s : State) : Finals
  | .pair k => if k = s.region ∧ s.phase = .sealed then some (.pair s.mem) else none
  | .field k n => if k = s.region then (s.resolved n).map Snapshot.scalar else none

/-- Ghost query. No corresponding runtime expression exists. -/
def readFinal (s : State) (γ : Name) : Except Fault Snapshot :=
  match valuation s γ with
  | none => .error .unresolved
  | some v => .ok v

abbrev Future := LifetimeLogic.Future step
abbrev Observation := LifetimeLogic.Observation step (fun t => t.phase = .sealed) valuation

theorem resolve {s : State} {P : Finals → Prop} (obs : Observation s P)
    (done : s.phase = .sealed) : P (valuation s) :=
  LifetimeLogic.Observation.resolve obs done

end BorrowTest.Borrow
