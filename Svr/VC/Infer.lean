import Svr.VC.Plan
import Svr.Spec.Predicate

/-! Optional postcondition candidates for unannotated bodies. The default
precondition is always just the machine input ranges. Candidates must pass
the same verification conditions and kernel checks as user-written clauses, before any caller
can use them. No precondition is inferred from a failing path. -/
namespace Svr.VC.Infer
open Svr.Rust Svr.Semantics Svr.Spec

open Symbolic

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

/-- A closed loop can rule out a returning path without supplying any
result equation. Rows are in DFS postorder. If there is a path from a
loop header to a return, its suffix after the last back edge starts at a
header and uses only earlier rows. In that case keep the conservative
fallback for loops that can exit. Only inference uses this filter. The
proof still visits every branch and checks every back edge. -/
private def returning (plan : Plan) : Option (Nat → Bool) := do
  if !plan.rows.any (·.loop.isSome) then return fun _ => true
  let mut live : Array Bool := #[]
  for row in plan.rows do
    let exits := match row.info.action with
      | .ret _ => true
      | _ => row.children.any fun j => live[j]?.getD false
    if exits && row.loop.isSome then return ← none
    live := live.push exits
  return fun i => live[i]?.getD false

private def collect (plan : Plan) (canReturn : Nat → Bool)
    (posts : List (Signature × List Clause)) (inputs : Nat) :
    Nat → Nat → Env → List Clause → List Clause
  | 0, _, _, _ => []
  | fuel+1, index, env, path =>
    if !canReturn index then [] else
    match plan.rows[index]? with
    | none => []
    | some row =>
      let next := fun j => collect plan canReturn posts inputs fuel j
      match row.info.action, row.children with
      | .ret xs, _ => xs.zipIdx.filterMap fun (x,i) => do
        let (e, _) ← subst env x
        let eq := Clause.scalar (.bin .eq (.slot (inputs+i)) e)
        return path.foldl (fun c p => .either (.neg p) c) eq
      | .clear base width _, [j] => next j (replace env base (List.replicate width none)) path
      | a@(.rmw ..), [j] => next j (update env a) path
      | .assign base _ rhs _, [j] =>
        next j (replace env base ((Svr.Logic.exactFields rhs).map (subst env))) path
      | .switch p cases _, js =>
        if let [j] := js.filter canReturn then next j env path else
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
  match returning plan with
  | none => []
  | some live => collect plan live posts sg.inputs.length plan.rows.size (plan.rows.size - 1) env []

end Svr.VC.Infer
