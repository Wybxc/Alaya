import Svr.Verification.Assertions.Rules

/-! Select a whole array or a single cell at a raw access. No allocation
is inferred from the mere presence of an address. For an array the
decomposition, offset and capacity are all checked by the VC rules. -/
namespace Svr.Verification.Assertions
open Lean Svr.Rust Svr.Semantics Svr.VC
open Alaya.BI (expose)

private def ints := mkApp (mkConst ``List [.zero]) (mkConst ``Int)
private def emptyList := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Int)
private def cons (v xs : Expr) := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Int) v xs
private def append (xs ys : Expr) := mkApp3 (mkConst ``List.append [.zero]) (mkConst ``Int) xs ys

private def lengthOf (xs : Expr) :=
  mkApp (mkConst ``Int.ofNat) (mkApp2 (mkConst ``List.length [.zero]) (mkConst ``Int) xs)

private def offsetProof (i xs : Expr) := arithmetic (mkIntEq i (lengthOf xs))

/-- A visible head or an explicit list split can identify an initialized
element. We do not guess unknown elements of an opaque sequence. -/
private def decompose (all : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let xs := expose all
  let (before,after) :=
    if xs.isAppOf ``List.append || xs.isAppOf ``HAppend.hAppend then
      (xs.appFn!.appArg!,expose xs.appArg!)
    else (emptyList,xs)
  unless after.isAppOfArity ``List.cons 3 do return none
  return some (before,after.appFn!.appArg!,after.appArg!)

def bufferLifetime (c : Context) (p q : Expr)
    (step : Expr → Expr → MetaM Answer) : MetaM Answer := do
  let a := q.getAppArgs
  let (cell,ty,k) := (a[2]!,a[3]!,q.appArg!)
  let block (xs key cap : Expr) :=
    mkApp3 cell (mkApp2 (mkConst ``CellPath.array) ty xs) key cap
  if q.isAppOf ``Resource.allocateBuffer then
    let n := a[4]!
    let next ← abstractOver `fresh (mkConst ``Int) fun key => do
      abstractOver `bounds (mkAnd (valid key (.address false))
        (mkIntLT (mkIntLit 0) (← Meta.mkAppM ``Int.emod #[key,toExpr Radium.Handle.radix]))) fun _ =>
        step (c.sep (block emptyList key n) p) (mkApp k key)
    return {next with proof := c.law ``Resource.allocating #[p,cell,ty,n,k,next.proof]}
  let (key,n) := (a[4]!,a[5]!)
  let values ← Meta.mkFreshExprMVar ints
  let some s ← c.select p (block values key n) (some sameArguments)
    | throwError "deallocation requires the whole buffer at {key} with capacity {n}"
  let xs ← instantiateMVars values
  if xs.hasMVar then throwError "unknown initialized prefix at deallocation"
  let next ← step s.frame k
  let split ← instantiateMVars s.proof
  let proof := c.law ``Resource.freeing #[p,k,s.frame,cell,ty,key,n,xs,split,next.proof]
  return {next with proof}

def bufferCopy (c : Context) (p q : Expr)
    (step : Expr → Expr → MetaM Answer) : MetaM Answer := do
  let a := q.getAppArgs
  let (cell,ty,src,dst,n,k) := (a[2]!,a[3]!,a[4]!,a[5]!,a[6]!,q.appArg!)
  let block (xs key cap : Expr) :=
    mkApp3 cell (mkApp2 (mkConst ``CellPath.array) ty xs) key cap
  let dstCap ← Meta.mkFreshExprMVar (mkConst ``Int)
  let srcCap ← Meta.mkFreshExprMVar (mkConst ``Int)
  let values ← Meta.mkFreshExprMVar ints
  let some out ← c.select p (block emptyList dst dstCap) (some sameArguments)
    | throwError "copy requires an empty destination buffer"
  let some input ← c.select out.frame (block values src srcCap) (some sameArguments)
    | throwError "copy requires a separate initialized source buffer"
  let xs ← instantiateMVars values
  let toCap ← instantiateMVars dstCap
  let fromCap ← instantiateMVars srcCap
  if xs.hasMVar || toCap.hasMVar || fromCap.hasMVar then throwError "unknown buffer at copy"
  let some offset ← offsetProof n xs
    | throwError "copy count must match the initialized prefix"
  let some space ← arithmetic (mkIntLE n toCap)
    | throwError "copy count may exceed the destination capacity"
  let next ← step (c.sep (block xs dst toCap) (c.sep (block xs src fromCap) input.frame)) k
  let proof := c.law ``Resource.copying #[p,k,out.frame,input.frame,cell,ty,src,dst,n,fromCap,
    toCap,xs,offset,space,← instantiateMVars out.proof,← instantiateMVars input.proof,next.proof]
  return {next with proof}

/-- Find an original allocation for a pointer inside it. The mathematical
equality is checked before selecting a candidate, so unrelated arrays in
the frame are left alone. -/
private def interior (c : Context) (p cell key i ty : Expr) (stride : Nat) :
    MetaM (Option Alaya.BI.Mode.Selection) := do
  c.focus (fun target => do
    unless target.getAppNumArgs ≥ 3 do return false
    let path := target.appFn!.appFn!.appArg!
    unless path.isAppOfArity ``CellPath.array 2 && path.appFn!.appArg! == ty do return false
    -- A callee projects its slice ids. Array paths are unchanged, but
    -- the two cell functions agree only after applying this path.
    unless ← Meta.isDefEq target.appFn!.appFn! (mkApp cell path) do return false
    let some (before,_,_) ← decompose path.appArg! | return false
    let base := target.appFn!.appArg!
    let addr := mkApp2 (mkConst ``Int.add) base
      (mkApp2 (mkConst ``Int.mul) (lengthOf before) (toExpr (stride : Int)))
    return (← arithmetic (mkAnd (mkIntEq i (mkIntLit 0)) (mkIntEq key addr))).isSome) p

def borrowElement (t : Task) (c : Context) (p q : Expr)
    (step : Expr → Expr → MetaM Answer) : MetaM Answer := do
  let a := q.getAppArgs
  let (cell,ty,key,i,k) := (a[2]!,a[3]!,a[4]!,a[5]!,q.appArg!)
  let some element := t.graph.rows.findSome? fun row =>
      match row.info.action with
      | .formIndex _ element .. => if toExpr element == ty then some element else none
      | _ => none
    | throwError "unknown borrowed element type"
  let cap ← Meta.mkFreshExprMVar (mkConst ``Int)
  let values ← Meta.mkFreshExprMVar ints
  let block := mkApp3 cell (mkApp2 (mkConst ``CellPath.array) ty values) key cap
  let some s ← c.select p block (some sameArguments)
    | throwError "element loan requires ownership of the buffer at {key}"
  let xs ← instantiateMVars values
  let capacity ← instantiateMVars cap
  if xs.hasMVar || capacity.hasMVar then throwError "unresolved buffer contents or capacity"
  let some bound ← arithmetic (mkIntLT i (lengthOf xs))
    | throwError "element loan requires an initialized element at {i} in {xs}"
  let addr := mkApp2 (mkConst ``Int.add) key
    (mkApp2 (mkConst ``Int.mul) i (toExpr (element.layout.size : Int)))
  let split ← instantiateMVars s.proof
  let retained ← instantiateMVars block
  let next ← abstractOver `address (valid addr (.address false)) fun _ =>
    step (c.sep retained s.frame) (mkApp k addr)
  let proof := c.law ``Resource.lending
    #[p,s.frame,cell,ty,key,i,k,capacity,xs,bound,split,next.proof]
  return {next with proof}

def rawAccess (t : Task) (c : Context) (p q : Expr)
    (step : Expr → Expr → MetaM Answer) : MetaM Answer := do
  let a := q.getAppArgs
  let (cell,key,i,ty,k) := (a[2]!,a[3]!,a[4]!,a[5]!,q.appArg!)
  let load := q.isAppOf ``Resource.rawRead
  let z := a[6]!
  let some element := t.graph.rows.findSome? fun row =>
      match row.info.action with
      | .loadIndex _ src _ | .storeIndex src _ _ =>
        if toExpr src.element == ty then some src.element else none
      | _ => none
    | throwError "unknown buffer element type"
  let array (addr xs cap : Expr) :=
    mkApp3 cell (mkApp2 (mkConst ``CellPath.array) ty xs) addr cap
  let cap ← Meta.mkFreshExprMVar (mkConst ``Int)
  let xs ← Meta.mkFreshExprMVar ints
  let direct ← c.select p (array key xs cap) (some sameArguments)
  let candidate ← if direct.isSome then pure direct else interior c p cell key i ty element.layout.size
  if let some s := candidate then
    let base := if direct.isSome then key else s.selected.appFn!.appArg!
    let block := array base
    let contents ← if direct.isSome then instantiateMVars xs
      else pure s.selected.appFn!.appFn!.appArg!.appArg!
    let capacity ← if direct.isSome then instantiateMVars cap else pure s.selected.appArg!
    let split ← instantiateMVars s.proof
    if contents.hasMVar || capacity.hasMVar then throwError "unresolved buffer contents or capacity"
    let r := s.frame
    if !load && direct.isSome then
      let some space ← arithmetic (mkIntLT i capacity)
        | throwError "cannot prove buffer write index {i} is below capacity {capacity}"
      if let some offset ← offsetProof i contents then
        let updated := append contents (cons z emptyList)
        let next ← step (c.sep (block updated capacity) r) k
        let proof := c.law ``Resource.appending
          #[p,k,r,cell,key,i,ty,z,capacity,contents,offset,space,split,next.proof]
        return {next with proof}
    let some (before,v,tail) ← decompose contents
      | throwError "buffer access requires an initialized element at {i} in {contents}"
    let offset ← if direct.isSome then do
        let some h ← offsetProof i before
          | throwError "buffer access does not match the initialized prefix at {i}"
        pure (mkAppN (mkConst ``Resource.atBase) #[ty,key,i,before,h])
      else do
        let addr := mkApp2 (mkConst ``Int.add) base
          (mkApp2 (mkConst ``Int.mul) (lengthOf before) (toExpr (element.layout.size : Int)))
        let some h ← arithmetic (mkAnd (mkIntEq i (mkIntLit 0)) (mkIntEq key addr))
          | throwError "invalid pointer offset"
        pure (mkAppN (mkConst ``Resource.atOffset) #[ty,base,key,i,before,h])
    if load then
      let finish (keep : Bool) : MetaM Answer := do
        let out := block (if keep then contents else before) capacity
        let next ← abstractOver `loaded (valid v element) fun _ => step (c.sep out r) (mkApp k v)
        let proof := c.law ``Resource.readingRange
          #[p,r,cell,base,key,i,ty,k,capacity,before,v,tail,toExpr keep,offset,split,next.proof]
        return {next with proof}
      let state ← saveState
      try return ← finish true
      catch _ =>
        state.restore
        return ← finish false
    let some space ← arithmetic (mkIntLT (lengthOf before) capacity)
      | throwError "cannot prove space for buffer overwrite"
    let updated := append before (cons z tail)
    let next ← step (c.sep (block updated capacity) r) k
    let proof := c.law ``Resource.writingRange
      #[p,k,r,cell,base,key,i,ty,z,capacity,before,cons v tail,offset,space,split,next.proof]
    return {next with proof}
  let point := mkApp2 cell (mkApp2 (mkConst ``CellPath.buffer) key ty) i
  if load then
    let next ← step p (c.law ``Resource.read #[point,ty,k])
    return {next with proof := c.law ``Resource.readSingle #[p,cell,key,i,ty,k,next.proof]}
  let next ← step p (c.law ``Resource.write #[point,z,k])
  return {next with proof := c.law ``Resource.writeSingle #[p,k,cell,key,i,ty,z,next.proof]}

end Svr.Verification.Assertions
