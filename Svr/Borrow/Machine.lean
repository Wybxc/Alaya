import Svr.Borrow.Interface

/-! A region is one invocation's input reborrow of an exclusive pair.
The parent loan ends on return of the last field loan. A later reborrow
of the caller's pair uses a new generation. -/
namespace Svr.Borrow

structure Region where
  allocation : Nat
  generation : Nat
  deriving DecidableEq, Repr

inductive Name where
  | pair (region : Region)
  | field (region : Region) (serial : Nat)
  deriving DecidableEq, Repr

inductive Frames where
  | primary
  | nested (serial : Nat) (parent : Frames)
  deriving DecidableEq, Repr

def Frames.top : Frames → Nat
  | .primary => 0
  | .nested n _ => n

inductive Phase where
  | parent
  | field (i : Side) (stack : Frames)
  | sealed
  deriving DecidableEq, Repr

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

def record (old : Nat → Option Int) (n : Nat) (z : Int) :=
  fun m => if m = n then some z else old m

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
      | .primary => Phase.sealed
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

inductive Future (s : State) : State → Prop where
  | now : Future s s
  | later {t u : State} (prefixSteps : Future s t) (γ : Name) (a : Action)
      (accepted : step t γ a = .ok u) : Future s u

/-- Quantify over all legal completions. Evidence may only be projected
as a statement about current values once the relevant loans are sealed. -/
def Observation (s : State) (P : Finals → Prop) : Prop :=
  ∀ t, Future s t → t.phase = .sealed → P (valuation t)

theorem resolve {s : State} {P : Finals → Prop} (obs : Observation s P)
    (done : s.phase = .sealed) : P (valuation s) :=
  obs s .now done

theorem Future.trans {s t u : State} (h : Future s t) (k : Future t u) : Future s u := by
  induction k with
  | now => exact h
  | later _ γ a accepted ih => exact .later ih γ a accepted

theorem Observation.mono {s t : State} {P : Finals → Prop} (obs : Observation s P)
    (f : Future s t) : Observation t P :=
  fun u more => obs u (f.trans more)

end Svr.Borrow
