import Svr.Verification.Assertions.Bind
import Svr.VC.Entailment

/-! Small normal forms for already checked demands. A symbolic slot is a
Lean expression in the current scope. No claim about the optimizer is
trusted: the proof at each entry must also typecheck against the unmodified
closed demand constructed by `Resource.Proves.row`. -/
namespace Svr.Verification.Assertions
open Lean Svr.Rust Svr.Semantics Svr.Logic Svr.VC

def bounds (entries : List (ScalarType × Expr)) : Expr :=
  entries.foldr (fun (t,v) acc =>
    mkAnd (mkIntLE (toExpr t.lo) v) (mkAnd (mkIntLE v (toExpr t.hi)) acc)) (mkConst ``True)

def valid (v : Expr) (t : ScalarType) :=
  mkAnd (mkIntLE (toExpr t.lo) v) (mkIntLE v (toExpr t.hi))

def guardFor (ctx : Context) (p q : Expr) : Expr :=
  mkApp4 (mkConst ``Resource.require) ctx.carrier ctx.bi p q

private def arrive (t : Task) (ctx : Context) (h : Header) (fuel : Option Expr)
    (s : Scope) : MetaM Expr := do
  let ty := ghostType h.vars
  Meta.withLocalDeclD `next ty fun w => do
    let here := {ctx with ghosts := project w h.vars ++ ctx.ghosts}
    let inv ← assertion t here s h.inv
    let goal ← match fuel with
      | none => pure inv
      | some n => do pure (guardFor ctx (← Meta.mkLt (← measure t here s h.rank) n) inv)
    let body ← Meta.mkLambdaFVars #[w] goal
    let post := mkApp4 (mkConst ``Alaya.BI.existsOf) ctx.carrier ty ctx.bi body
    return guardFor ctx (← stable t ctx h s) post

/-- A barrier for elaboration, transparent to the Rust semantics.
The prover constructs an actual cut through `claim` at this point. -/
@[irreducible] def checkpoint {A : Type} (_index : Nat) (_claim next : A) : A := next

theorem through {A : Type} (b : Noel.BI A) (i : Nat) (p q r : A)
    (first : Alaya.BI.entails b p q) (second : Alaya.BI.entails b q r) :
    Alaya.BI.entails b p (checkpoint i q r) := by
  unfold checkpoint
  letI := b
  exact Alaya.BI.localCut (Alaya.BI.trans b _ _ _ first (Alaya.BI.whole b q))
    (Alaya.BI.trans b _ _ _ (Alaya.BI.removeRight b q) second)

theorem throughFrame {A : Type} (b : Noel.BI A) (i : Nat) (p x q r k : A)
    (split : Alaya.BI.entails b p (Alaya.BI.sep b x r))
    (establish : Alaya.BI.entails b x q)
    (next : Alaya.BI.entails b (Alaya.BI.sep b q r) k) :
    Alaya.BI.entails b p (checkpoint i q k) := by
  unfold checkpoint
  letI := b
  exact Alaya.BI.localCut
    (Alaya.BI.trans b _ _ _ split (Alaya.BI.mono b _ _ _ _ establish (Alaya.BI.refl b r))) next

/-- Keep the author's steps attached to the row until all of them have
been checked. The demand records each claim in the concrete snapshot. -/
@[irreducible] def localClaims {A : Type} (b : Noel.BI A)
    (_row : Nat) (s : Values) (steps : Steps) (next : A) : A :=
  letI := b
  Resource.atPoint s next steps

private def writeFields (s : Scope) (start : Nat) (vs : List Expr) : Scope :=
  fun i => if start ≤ i then vs[i-start]?.getD (s i) else s i

private def testCases (key : Expr) (keys : List Int) (branches : List Expr) : MetaM Expr := do
  let some fallback := branches.getLast? | throwError "missing switch targets"
  let mut term := fallback
  for (n,next) in (keys.zip branches).reverse do
    term ← Meta.mkAppM ``ite #[mkIntEq key (toExpr n),next,term]
  return term

def flow (t : Task) (ctx : Context) (fuel : Option Expr)
    (index : Nat) (s : Scope) : Nat → MetaM Expr
  | 0 => throwError "cyclic proof without an invariant"
  | depth+1 => do
    let some row := t.graph.rows[index]? | throwError "missing row"
    let follow := fun (j : Nat) (state : Scope) => do
      if let some h := t.headers.find? (·.index == j) then
        arrive t ctx h fuel state
      else
        flow t ctx fuel j state depth
    let next := fun (state : Scope) => do
      let [j] := row.children | throwError "expected a single successor"
      follow j state
    let guard := guardFor ctx
    let callee (site : Svr.Semantics.Index) (i : Expr) :=
      mkApp2 ctx.cells (mkNatLit site.slot) i
    let inside (site : Svr.Semantics.Index) (i : Expr) :=
      mkAnd (mkIntLE (mkIntLit 0) i) (mkIntLT i (math s site.length))
    let goal ← match row.info.action with
      | .ret xs => do
        let out := (xs.head?.map (math s)).getD (mkIntLit 0)
        let claim ← predicate t.lib ctx t.post (← ctx.arguments t.sig (ctx.input t.sig) t.post (some out))
        let typed := bounds (t.sig.outputs.zip (xs.map (math s)))
        let arity := mkNatEq (mkNatLit xs.length) (mkNatLit t.sig.outputs.length)
        pure (guard (mkAnd typed arity) claim)
      | .fault => pure (mkApp3 (mkConst ``Alaya.BI.pureFact) ctx.carrier ctx.bi (mkConst ``False))
      | .call i args d => do
        let some slot := t.graph.slots[i]? | throwError "missing spatial import at {row.site.control.pc}"
        let .direct _ := d.resume | throwError "spatial calls require a by-value return"
        unless d.loans.isEmpty do throwError "expected scalar and slice arguments for a spatial call"
        let vs := args.map (math s)
        let input := mkApp (mkConst ``ofFields) (← Meta.mkListLit (mkConst ``Int) vs)
        let views := ctx.law ``Spatial.projectCells #[ctx.cells,toExpr d.bases]
        let k ← Meta.withLocalDeclD `result (mkConst ``Values) fun r => do
          let result := (List.range d.result.length).map (vals r)
          Meta.mkLambdaFVars #[r] (← next (writeFields s d.dest result))
        let goal := ctx.law ``Resource.invoke #[slot.term,views,input,k]
        pure (guard (bounds (slot.signature.inputs.zip vs)) goal)
      | .jump _ | .clear .. => next s
      | .assign base ts rhs _ => do
        let vs := (exactFields rhs).map (math s)
        pure (guard (bounds (ts.zip vs)) (← next (writeFields s base vs)))
      | .guard test _ => do pure (guard (mkIntEq (math s test) (mkIntLit 1)) (← next s))
      | .switch test cases _ => do
        let branches ← row.children.mapM (follow · s)
        testCases (math s test) (cases.map Prod.fst) branches
      | .loadIndex base src _ => do
        let i := math s src.index
        let cont ← Meta.withLocalDeclD `value (mkConst ``Int) fun v => do
          Meta.mkLambdaFVars #[v] (← next (writeFields s base [v]))
        pure (guard (inside src i) (mkApp5 (mkConst ``Resource.read)
          ctx.carrier ctx.bi (callee src i) (toExpr src.element) cont))
      | .storeIndex dst value _ => do
        let i := math s dst.index
        let z := math s value
        pure (guard (inside dst i) (guard (valid z dst.element) (mkApp5 (mkConst ``Resource.write)
          ctx.carrier ctx.bi (callee dst i) z (← next s))))
    if let some a := row.info.marks.predicate then
      if let .checkpoint f := a.claim then
        let claim ← assertion t ctx s f
        return mkApp4 (mkConst ``checkpoint) ctx.carrier (mkNatLit index) claim goal
    if !row.info.marks.steps.isEmpty then
      let vs := (List.range t.graph.code.body.fields.length).map s
      let state := mkApp (mkConst ``ofFields) (← Meta.mkListLit (mkConst ``Int) vs)
      return ctx.law ``localClaims #[mkNatLit index,state,toExpr row.info.marks.steps,goal]
    return goal

end Svr.Verification.Assertions
