import Svr.Verification.Assertions.Predicates

/-! The contract arguments are universally quantified. Loop binders are
witnesses on arrival and arbitrary fresh values under the induction
hypothesis. Their types and the body of every predicate are checked by
the same kernel as the user-supplied lemmas. -/
namespace Svr.Verification.Assertions
open Lean Svr.Rust Svr.Semantics Svr.Logic.Spatial Svr.VC

def ghostType : Bindings → Expr
  | [] => mkConst ``Unit
  | [(_,t)] => t
  | (_,t) :: more => mkApp2 (mkConst ``Prod [0,0]) t (ghostType more)

def project (x : Expr) : Bindings → Bindings
  | [] => []
  | [(name,_)] => [(name,x)]
  | (name,_) :: more => (name,mkProj ``Prod 0 x) :: project (mkProj ``Prod 1 x) more

def extend (ctx : Context) (args : Bindings) : MetaM Context := do
  for (n,_) in args do
    if ctx.ghosts.any (·.1 == n) then throwError "ghost '{n}' shadows an enclosing binding"
  return {ctx with ghosts := args ++ ctx.ghosts}

structure Header where
  index : Nat
  vars : Bindings
  inv : Application
  rank : Option Application
  rules : List Svr.Spec.Member
  stable : List Nat

structure Task where
  graph : Graph
  lib : Library
  sig : Svr.Rust.Signature
  vars : Bindings
  pre : Application
  post : Application
  headers : Array Header
  fields : Option Constraints
  facts : Option (Expr × Expr)

def bind (g : Graph) (lib : Library) (fields : Option Constraints := none)
    (facts : Option (Expr × Expr) := none) : MetaM Task := do
  let .contract names pre post := g.contract.claim | throwError "missing contract"
  let vars ← lib.binders names pre
  let sig := g.code.body.cfg.signature
  let changed := g.rows.toList.flatMap (fun r => Symbolic.writes r.info.action)
  -- This only proposes equalities. The initial and step proofs must
  -- establish them at every incoming edge, just like the user invariant.
  let fixed := (List.range sig.inputs.length).filter (!changed.contains ·)
  let headers ← g.headers.mapM fun index => do
    let some row := g.rows[index]? | throwError "missing loop header"
    let some a := row.info.marks.predicate | throwError "missing invariant"
    let .invariant ns inv rank := a.claim | throwError "expected a loop invariant"
    let locals ← lib.binders ns inv
    let init := row.site.control.storage.initialized
    return Header.mk index locals inv rank a.rules (fixed.filter init.contains)
  return ⟨g,lib,sig,vars,pre,post,headers,fields,facts⟩

def stable (t : Task) (ctx : Context) (h : Header) (s : Scope) : MetaM Expr := do
  let mut p := mkConst ``True
  for i in h.stable.reverse do p := mkAnd (← Meta.mkEq (s i) (ctx.input t.sig i)) p
  if let some spec := t.fields then
    p := mkAnd ((mkApp spec.pre ctx.seed).headBeta) p
  return p

def assertion (t : Task) (ctx : Context) (s : Scope) (p : Application) : MetaM Expr := do
  predicate t.lib ctx p (← ctx.arguments t.sig s p)

def measure (t : Task) (ctx : Context) (s : Scope) (p : Application) : MetaM Expr := do
  predicate t.lib ctx p (← ctx.arguments t.sig s p) true

def cut (t : Task) (graph : Reified) (ctx : Context) (h : Header) : MetaM Expr := do
  let some node := graph.nodes[h.index]? | throwError "missing loop proof"
  Meta.withLocalDeclD `s (mkConst ``Values) fun s => do
    let ty := ghostType h.vars
    let fixed ← Meta.mkLambdaFVars #[s] (← stable t ctx h (vals s))
    Meta.withLocalDeclD `w ty fun w => do
      let here ← extend ctx (project w h.vars)
      let inv ← Meta.mkLambdaFVars #[s,w] (← assertion t here (vals s) h.inv)
      let value ← match h.rank with
        | none => pure (toExpr (none : Option Nat))
        | some r => Meta.mkAppM ``Option.some #[← measure t here (vals s) r]
      let rank ← Meta.mkLambdaFVars #[s,w] value
      return mkAppN (mkConst ``Resource.Cut.mk)
        #[t.graph.source,ctx.carrier,node.site,ty,fixed,inv,rank,node.need,node.proof]

def derivation (t : Task) (graph : Reified) (args : Bindings) : MetaM Expr :=
  withContext args fun ctx => do
    let cuts ← t.headers.mapM (cut t graph ctx)
    let ty := mkApp2 (mkConst ``Resource.Cut) t.graph.source ctx.carrier
    let binders := #[ctx.carrier,ctx.bi,ctx.cells,ctx.seed]
    let f ← Meta.mkLambdaFVars binders (← Meta.mkListLit ty cuts.toList)
    let root := graph.entry
    return mkApp4 (mkConst ``Resource.Derivation.mk) t.graph.source root.need root.proof f

end Svr.Verification.Assertions
