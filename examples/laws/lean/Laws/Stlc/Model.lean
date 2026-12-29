import Alaya.Language.Audit

/-! Simply typed lambda terms with de Bruijn indices and explicit domain
annotations. Substitution is simultaneous and shifts images at a binder. -/
namespace Laws.Stlc

inductive Tp where
  | base
  | arr (domain codomain : Tp)
  deriving DecidableEq, Repr

inductive Tm where
  | var (index : Nat)
  | abs (domain : Tp) (body : Tm)
  | app (fn arg : Tm)
  deriving DecidableEq, Repr

abbrev Ctx := List Tp
abbrev Sub := Nat → Tm

def lookup (g : List Tp) (n : Nat) (a : Tp) := g[n]? = some a

inductive Typed : Ctx → Tm → Tp → Prop where
  | variableAt : lookup g i a → Typed g (.var i) a
  | abstraction : Typed (a :: g) t b → Typed g (.abs a t) (.arr a b)
  | application : Typed g f (.arr a b) → Typed g x a → Typed g (.app f x) b

def under (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => r i + 1

def rename (r : Nat → Nat) : Tm → Tm
  | .var i => .var (r i)
  | .abs a t => .abs a (rename (under r) t)
  | .app f x => .app (rename r f) (rename r x)

def up (s : Nat → Tm) : Sub
  | 0 => .var 0
  | i+1 => rename Nat.succ (s i)

def sub (s : Nat → Tm) : Tm → Tm
  | .var i => s i
  | .abs a t => .abs a (sub (up s) t)
  | .app f x => .app (sub s f) (sub s x)

def single (x : Tm) : Sub
  | 0 => x
  | i+1 => .var i

/-- Full one-step compatible closure of beta, including under abstractions. -/
inductive Step : Tm → Tm → Prop where
  | beta : Step (.app (.abs a t) x) (sub (single x) t)
  | body : Step t t' → Step (.abs a t) (.abs a t')
  | fn : Step f f' → Step (.app f x) (.app f' x)
  | arg : Step x x' → Step (.app f x) (.app f x')

def Maps (g d : List Tp) (r : Nat → Nat) := ∀ i a, lookup g i a → lookup d (r i) a
def Env (g d : List Tp) (s : Nat → Tm) := ∀ i a, lookup g i a → Typed d (s i) a

theorem map_under (g d : List Tp) (r : Nat → Nat) (a : Tp) (h : Maps g d r) :
    Maps (a :: g) (a :: d) (under r) := by
  intro i b v
  cases i with
  | zero => exact v
  | succ j => simpa [lookup, under] using h j b (by simpa [lookup] using v)

theorem rename_typed (typed : Typed g t a) (h : Maps g d r) : Typed d (rename r t) a := by
  induction typed generalizing d r with
  | variableAt v => exact .variableAt (h _ _ v)
  | abstraction _ ih => exact .abstraction (ih (map_under _ _ _ _ h))
  | application _ _ ihf ihx => exact .application (ihf h) (ihx h)

theorem weaken (h : Typed g t a) (b : Tp) : Typed (b :: g) (rename Nat.succ t) a :=
  rename_typed h (fun i c v => by simpa [lookup] using v)

theorem liftEnv (g d : List Tp) (s : Nat → Tm) (a : Tp) (h : Env g d s) :
    Env (a :: g) (a :: d) (up s) := by
  intro i b v
  cases i with
  | zero => exact .variableAt (by simpa [lookup] using v)
  | succ j => exact weaken (h j b (by simpa [lookup] using v)) a

theorem singletonEnv (g : List Tp) (x : Tm) (a : Tp) (h : Typed g x a) :
    Env (a :: g) g (single x) := by
  intro i b v
  cases i with
  | zero =>
    have same : a = b := by simpa [lookup] using v
    exact same ▸ h
  | succ j => exact .variableAt (by simpa [lookup] using v)

theorem avoids_capture (a : Tp) :
    sub (single (.var 0)) (.abs a (.var 1)) = .abs a (.var 1) := rfl

theorem capture_is_wrong (a : Tp) :
    sub (single (.var 0)) (.abs a (.var 1)) ≠ .abs a (.var 0) := by
  rw [avoids_capture]
  simp

run_meta Alaya.Language.audit [``map_under, ``rename_typed, ``weaken, ``liftEnv, ``singletonEnv,
  ``avoids_capture, ``capture_is_wrong]

end Laws.Stlc
