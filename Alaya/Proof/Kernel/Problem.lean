import Alaya.Proof.Judgment
import Alaya.Spec.Local
import Lean.Expr

/-! An independently supplied claim and the logical specification checked by Lean. -/

namespace Alaya.Proof

/-- The index bound is checked by conversion in the kernel, even when replay
runs without an elaborator's type class search tables. -/
def typeAt (n i : Nat) (ok : decide (i < n) = true) (η : TyEnv n) : Type :=
  η ⟨i, of_decide_eq_true ok⟩

structure Claim where
  name : Id
  definitions : List SpecFn := []
  allowed : List Id := []
  params : Nat := 0
  context : LocalContext := {}
  target : Raw
  deriving Repr

structure Rule where
  id : Id
  params : Nat
  statement : Raw
  theoremName : Lean.Name

/-- A verifier-owned Lean library and the schemas of its registered theorems.
The kernel checks the result against the library constant named by `baseName`. -/
structure Environment where
  types : TypeSig
  model : TypeInterp types
  base : Library model
  baseName : Lean.Name
  rules : List Rule

variable {S : TypeSig} {M : TypeInterp S}

def extend (r : ValidRegistry M) : List SpecFn → Result (ValidRegistry M)
  | [] => .ok r
  | d :: ds => do extend (← r.register d) ds

def Environment.registry (env : Environment) (c : Claim) : Result (ValidRegistry env.model) := do
  extend (← ValidRegistry.ofLibrary env.base) c.definitions

def Environment.authorize (env : Environment) (ids : List Id) :
    Except String (Std.TreeMap Id Rule) := do
  let .ok allRules := IdIndex.build Rule.id env.rules | throw "catalog: ambiguous rule IDs"
  let mut table : Std.TreeMap Id Rule := ∅
  for id in ids do
    if table.contains id then throw s!"catalog: duplicate rule {id}"
    let some rule := allRules.table[id]? | throw s!"catalog: unknown rule {id}"
    table := table.insert id rule
  return table

/-- The kernel reduces this small list specification instead of an implementation
of a persistent tree. The compiler also checks the claim using the indexed path. -/
private def meaningOf (lib : Library M) : List SpecFn → Result (Library M)
  | [] => .ok lib
  | f :: fs =>
    match f.check lib.sig with
    | .error err => .error err
    | .ok d => meaningOf (lib.define d) fs

/-- The final theorem refers to the original claim, never an output supplied
by the certificate. An ill-typed input has no evidence. -/
def Claim.holds (lib : Library M) (c : Claim) : Prop :=
  match meaningOf lib c.definitions with
  | .error _ => False
  | .ok linked =>
    match checkAs linked.sig c.params [] (c.context.close c.target) .prop with
    | .error _ => False
    | .ok t => ∀ η : TyEnv c.params, denote linked.interp η Env.empty t.val

end Alaya.Proof
