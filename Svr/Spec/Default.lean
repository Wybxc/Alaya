import Svr.Program.Function
import Svr.Spec.Predicate

/-! Optional postcondition candidates for unannotated bodies. The default
precondition is always just the machine input ranges. Candidates must pass
the same WP and kernel checks as user-written clauses, before any caller
can use them. No precondition is inferred from a failing path. -/
namespace Svr.Spec.Default
open Svr.Program Svr.Rust

private abbrev Env := Nat → Option (Scalar × Nat)

private def subst (env : Env) : Scalar → Option (Scalar × Nat)
  | .num n => some (.num n, 1)
  | .slot i => env i
  | .bin op a b => do
    let (left, l) ← subst env a
    let (right, r) ← subst env b
    guard (l + r < 64)
    return (.bin op left right, l + r + 1)

private def replace (env : Env) (base : Nat) (xs : List (Option (Scalar × Nat))) : Env :=
  fun i => if base ≤ i && i < base + xs.length then xs[i-base]?.join else env i

/-- Read only unconditional result equations from a callee's public clauses.
Substitution with the argument environment also rejects equations which
refer back to other output slots. The implementation is never consulted. -/
private def instantiate (env : Env) (args : List Scalar) (width : Nat)
    (clauses : List Clause) : List (Option (Scalar × Nat)) :=
  let actual := args.map (subst env)
  (List.range width).map fun i =>
    clauses.findSome? fun
      | .scalar (.bin .eq (.slot j) rhs) =>
        if j == args.length + i then subst (fun k => actual[k]?.join) rhs else none
      | _ => none

private def collect (posts : List (List Clause)) (inputs outputs : Nat)
    (env : Env) (path : List Clause) : Code → List Clause
  | .fail => []
  | .ret base => (List.range outputs).filterMap fun i => do
      let (e, _) ← env (base + i)
      let eq := Clause.scalar (.bin .eq (.slot (inputs+i)) e)
      return path.foldl (fun c p => .either (.neg p) c) eq
  | .assign base _ xs next =>
    collect posts inputs outputs (replace env base (xs.map (subst env))) path next
  | .guard _ next | .proof _ _ _ next => collect posts inputs outputs env path next
  | .branch p yes no =>
    match subst env p with
    | some (e, _) =>
      if path.length ≥ 4 then [] else
        collect posts inputs outputs env (.scalar e :: path) yes ++
        collect posts inputs outputs env (.neg (.scalar e) :: path) no
    | none => []
  | .call target args base width next =>
    let results := instantiate env args width (posts[target]?.getD [])
    collect posts inputs outputs (replace env base results) path next

def infer (posts : List (List Clause)) (inputs outputs : Nat) (code : Code) : List Clause :=
  let env := fun i => if i < inputs then some (Scalar.slot i, 1) else none
  collect posts inputs outputs env [] code

end Svr.Spec.Default
