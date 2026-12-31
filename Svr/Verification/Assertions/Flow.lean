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

/-- Reduce the same public result restriction in callers and returns. -/
def observed (sg : Svr.Rust.Signature) (typed arity head : Expr) : Expr :=
  let choice := match sg.resultChoices with
    | none => mkConst ``True
    | some xs => mkApp2 (mkConst ``Svr.Spec.allowedResult) (toExpr (some xs)) head
  mkAnd typed (mkAnd arity choice)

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
      | some n => do
        let rank ← match h.rank with
          | some r => measure t here s r
          | none => pure (mkNatLit 0)
        pure (guardFor ctx (← Meta.mkLt rank n) inv)
    let body ← Meta.mkLambdaFVars #[w] goal
    let post := mkApp4 (mkConst ``Alaya.BI.existsOf) ctx.carrier ty ctx.bi body
    return guardFor ctx (← stable t ctx h s) post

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

/-- Resource.action requires False for an insufficient call guarantee.
Keep the location until the path assumptions have been checked. -/
def missingTotal (A : Type) (b : Noel.BI A) (_site : String) : A :=
  Alaya.BI.pureFact b False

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
      let path := match site.slot with
        | .fixed p => toExpr p
        | .buffer base ty => mkApp2 (mkConst ``CellPath.buffer) (math s base) (toExpr ty)
      mkApp2 ctx.cells path i
    let bufferKey (site : Svr.Semantics.Index) := match site.slot with
      | .buffer base _ => some (math s base)
      | .fixed (.buffer key _) => some (toExpr key)
      | .fixed _ => none
    let inside (site : Svr.Semantics.Index) (i : Expr) :=
      mkAnd (mkIntLE (mkIntLit 0) i) (mkIntLT i (math s site.length))
    let goal ← match row.info.action with
      | .ret xs => do
        let values := xs.map (math s)
        let result := mkApp (mkConst ``ofFields) (← Meta.mkListLit (mkConst ``Int) values)
        let claim ← match t.post with
          | some p => do predicate t.lib ctx p (← ctx.arguments t.sig (ctx.input t.sig) p (some fun i => values[i]?.getD (mkIntLit 0)))
          | none => outputClaim ctx t.sig result
        let claim := ctx.restrict t.fields claim (some result)
        let typed := bounds (t.sig.outputs.zip values)
        let arity := mkNatEq (mkNatLit xs.length) (mkNatLit t.sig.outputs.length)
        pure (guard (observed t.sig typed arity (values.headD (mkIntLit 0))) claim)
      | .fault => pure (mkApp3 (mkConst ``Alaya.BI.pureFact) ctx.carrier ctx.bi (mkConst ``False))
      | .call i args d => do
        let some slot := t.graph.slots[i]? | throwError "missing spatial import at {row.site.control.pc}"
        unless slot.mode.covers t.graph.mode do
          return ctx.law ``missingTotal #[mkStrLit s!"{row.site.control.pc}"]
        let .direct _ := d.resume | throwError "spatial calls require a by-value return"
        let vs := args.map (math s)
        let input := mkApp (mkConst ``ofFields) (← Meta.mkListLit (mkConst ``Int) vs)
        let views := ctx.law ``Spatial.projectCells #[ctx.cells,toExpr d.bases]
        let k ← Meta.withLocalDeclD `result (mkConst ``Values) fun r => do
          let result := (List.range d.result.length).map (vals r)
          let resumed := fun j =>
            if j ∈ d.loans then vals r (slot.signature.resultWidth + d.loans.idxOf j) else s j
          Meta.mkLambdaFVars #[r] (← next (writeFields resumed d.dest result))
        let goal := ctx.law ``Resource.invoke #[slot.term,views,input,k]
        pure (guard (bounds (slot.signature.inputs.zip vs)) goal)
      | .jump _ | .clear .. => next s
      | .rmw op base ty arg dest _ => do
        let old := s base
        let input := math s arg
        let z := mkApp4 (mkConst ``Rmw.next) (toExpr op) (toExpr ty) old input
        let out := writeFields (writeFields s base [z]) dest [old]
        pure (guard (mkAnd (valid old ty) (valid input ty)) (← next out))
      | .assign base ts rhs _ => do
        let vs := (exactFields rhs).map (math s)
        pure (guard (bounds (ts.zip vs)) (← next (writeFields s base vs)))
      | .guard test _ => do pure (guard (mkIntEq (math s test) (mkIntLit 1)) (← next s))
      | .switch test cases _ => do
        let branches ← row.children.mapM (follow · s)
        testCases (math s test) (cases.map Prod.fst) branches
      | .allocArray base ty count _ => do
        let n := math s count
        let bytes := mkNatMul (mkApp (mkConst ``Int.toNat) n) (mkNatLit ty.layout.size)
        let k ← Meta.withLocalDeclD `pointer (mkConst ``Int) fun key =>
          do Meta.mkLambdaFVars #[key] (← next (writeFields s base [key]))
        let limit := Svr.Logic.Spatial.bufferLimit ty t.graph.capacity
        let valid := mkAnd (mkIntLT (mkIntLit 0) n) (← Meta.mkLe bytes (mkNatLit limit))
        pure (guard valid (ctx.law ``Resource.allocateBuffer #[ctx.cells,toExpr ty,n,k]))
      | .copyArray ty src dst count _ => do
        pure (ctx.law ``Resource.copyBuffer
          #[ctx.cells,toExpr ty,math s src,math s dst,math s count,← next s])
      | .freeArray ty ptr count _ => do
        pure (ctx.law ``Resource.releaseBuffer
          #[ctx.cells,toExpr ty,math s ptr,math s count,← next s])
      | .allocate base ty value _ => do
        let z := math s value
        let k ← Meta.withLocalDeclD `pointer (mkConst ``Int) fun key =>
          do Meta.mkLambdaFVars #[key] (← next (writeFields s base [key]))
        pure (guard (valid z ty) (ctx.law ``Resource.create #[ctx.cells,toExpr ty,z,k]))
      | .release nullable ty value _ => do
        let key := math s value
        let tail ← next s
        let drop := guard (mkIntLT (mkIntLit 0) key)
          (ctx.law ``Resource.dispose #[ctx.cells,toExpr ty,key,tail])
        if nullable then Meta.mkAppM ``ite #[mkIntEq key (mkIntLit 0),tail,drop] else pure drop
      | .formIndex base ty ptr index _ => do
        let i := math s index
        let k ← Meta.withLocalDeclD `pointer (mkConst ``Int) fun key =>
          do Meta.mkLambdaFVars #[key] (← next (writeFields s base [key]))
        let range := mkAnd (mkIntLE (mkIntLit 0) i)
          (mkIntLT i (mkIntLit (Int.ofNat (2^63 / ty.layout.size))))
        pure (guard range (ctx.law ``Resource.borrowBuffer #[ctx.cells,toExpr ty,math s ptr,i,k]))
      | .loadIndex base src _ => do
        let i := math s src.index
        let cont ← Meta.withLocalDeclD `value (mkConst ``Int) fun v => do
          Meta.mkLambdaFVars #[v] (← next (writeFields s base [v]))
        let read := match bufferKey src with
          | some key => ctx.law ``Resource.rawRead #[ctx.cells,key,i,toExpr src.element,cont]
          | none => ctx.law ``Resource.read #[callee src i,toExpr src.element,cont]
        pure (guard (inside src i) read)
      | .storeIndex dst value _ => do
        let i := math s dst.index
        let z := math s value
        let cont ← next s
        let write := match bufferKey dst with
          | some key => ctx.law ``Resource.rawWrite #[ctx.cells,key,i,toExpr dst.element,z,cont]
          | none => ctx.law ``Resource.write #[callee dst i,z,cont]
        pure (guard (inside dst i) (guard (valid z dst.element) write))
    if !row.info.marks.steps.isEmpty then
      let vs := (List.range t.graph.code.body.fields.length).map s
      let state := mkApp (mkConst ``ofFields) (← Meta.mkListLit (mkConst ``Int) vs)
      return ctx.law ``localClaims #[mkNatLit index,state,toExpr row.info.marks.steps,goal]
    return goal

end Svr.Verification.Assertions
