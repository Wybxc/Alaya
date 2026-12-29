import Svr.VC.Plan
import Svr.Spec.Predicate

/-! Optional postcondition candidates for unannotated bodies. The default
precondition is always just the machine input ranges. Candidates must pass
the same verification conditions and kernel checks as user-written clauses, before any caller
can use them. No precondition is inferred from a failing path. -/
namespace Svr.VC.Infer
open Svr.Rust Svr.Semantics Svr.Spec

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

private def deliver (env : Env) (result : List (Option (Scalar × Nat))) (d : Delivery)
    (width : Nat) : Env :=
  let lent := fun i => if i ∈ d.loans then result[width + d.loans.idxOf i]?.join else env i
  replace lent d.dest (result.take d.result.length)

/-- Collect a bounded number of candidate implications. The budget affects
only inferred equalities, never the plan or the proofs of safety. -/
private def branches (test : Scalar) (path : List Clause) (go : Nat → List Clause → List Clause) :
    List Int → List Nat → List Clause
  | [], [other] => go other path
  | v :: vs, i :: is =>
    if path.length ≥ 4 then [] else
      let eq := Clause.scalar (.bin .eq test (.num v))
      go i (eq :: path) ++ branches test (.neg eq :: path) go vs is
  | _, _ => []

private def collect (plan : Plan) (posts : List (Signature × List Clause)) (inputs : Nat) :
    Nat → Nat → Env → List Clause → List Clause
  | 0, _, _, _ => []
  | fuel+1, index, env, path =>
    match plan.rows[index]? with
    | none => []
    | some row =>
      let next := fun j => collect plan posts inputs fuel j
      match row.info.action, row.children with
      | .ret xs, _ => xs.zipIdx.filterMap fun (x,i) => do
        let (e, _) ← subst env x
        let eq := Clause.scalar (.bin .eq (.slot (inputs+i)) e)
        return path.foldl (fun c p => .either (.neg p) c) eq
      | .clear base width _, [j] => next j (replace env base (List.replicate width none)) path
      | .assign base _ rhs _, [j] =>
        next j (replace env base ((Svr.Logic.exactFields rhs).map (subst env))) path
      | .switch p cases _, js =>
        match subst env p with
        | some (test, _) => branches test path (fun j => next j env) (cases.map Prod.fst) js
        | none => []
      | .call target args delivery, js =>
        match posts[target]? with
        | none => []
        | some (sg,clauses) =>
          let out := instantiate env args sg.outputs.length clauses
          let after := deliver env out delivery sg.resultWidth
          match delivery.resume, js with
          | .direct _, [j] => next j after path
          | .pointer _ choices, _ =>
            match out.head?.join with
            | some (test, _) => branches test path (fun j => next j after) (choices.map Prod.fst) js
            | none => []
          | _, _ => []
      | _, [j] => next j env path
      | _, _ => []

def infer (posts : List (Signature × List Clause)) (sg : Signature) (plan : Plan) : List Clause :=
  let env := fun i => sg.order[i]?.map (fun j => (Scalar.slot j, 1))
  collect plan posts sg.inputs.length plan.rows.size (plan.rows.size - 1) env []

end Svr.VC.Infer
