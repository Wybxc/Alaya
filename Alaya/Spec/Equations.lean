import Alaya.Spec.Unfold

/-! Definitions by cases over a registered eliminator. The input names constructors.
The library specifies their order and the eliminator's calling convention. -/

namespace Alaya

/-- A cases operator passes the original fields. A fold replaces direct recursive
fields with their results. Both take handlers first and the scrutinee last. -/
inductive Elimination where
  | cases
  | fold
  deriving Repr, BEq

/-- An adapter for a registered datatype. Type arguments to the eliminator are
the datatype's arguments followed by the result type. -/
structure Eliminator where
  typeId : Id
  constructors : List Id
  operator : Id
  kind : Elimination
  deriving Repr

/-- One branch, with the last constructor field at de Bruijn index zero. -/
structure Equation where
  constructor : Id
  body : Raw
  deriving Repr

/-- Equations for a unary function on an applied datatype. -/
structure Equations where
  id : Id
  typeParams : Nat := 0
  typeArgs : List RawTy := []
  result : RawTy
  branches : List Equation
  transparency : Transparency := .transparent
  deriving Repr

inductive EquationError where
  | typing (reason : Error)
  | unknownBranch (id : Id)
  | duplicateBranch (id : Id)
  | missingBranch (id : Id)
  | invalidRecursion (id : Id)
  | needsOriginalField (index : Nat)
  deriving Repr, BEq

namespace Equations

private abbrev Lower := Except EquationError

/-- Read the constructor's fields from its registered type scheme. -/
private def fields (s : Signature) (args : List RawTy) (domain : RawTy) (id : Id) :
    Lower (List RawTy) := do
  let some c := resolve Decl.id id s.consts | throw (.typing (.unknownConst id))
  let scheme := c.val.scheme
  if args.length != scheme.params then
    throw (.typing (.arity id scheme.params args.length))
  let ty ← (scheme.body.erase.instantiate args).mapError EquationError.typing
  splitArrows ty
where
  splitArrows : RawTy → Lower (List RawTy)
    | .arr a b => do return a :: (← splitArrows b)
    | result => if result == domain then .ok [] else .error (.typing (.mismatch domain result))

/-- A recursive call must use the same type parameters and target a direct
recursive field. A lambda inside a branch shifts the field indices. -/
private def lowerBody (f : Equations) (recursive : List Bool) (depth : Nat) : Raw → Lower Raw
  | .var i => do
    if i < depth then return .var i
    let some isRec := recursive[i - depth]? | throw (.typing (.unbound i))
    if isRec then throw (.needsOriginalField i)
    return .var i
  | .const id args =>
    if id == f.id then .error (.invalidRecursion id) else .ok (.const id args)
  | .app fn arg => do
    if let .const id ts := fn then
      if id == f.id then
        let .var i := arg | throw (.invalidRecursion id)
        unless ts == (List.range f.typeParams).map RawTy.param &&
            depth ≤ i && recursive[i - depth]? == some true do
          throw (.invalidRecursion id)
        return .var i
    return .app (← lowerBody f recursive depth fn) (← lowerBody f recursive depth arg)
  | .lam ty body => do return .lam ty (← lowerBody f recursive (depth + 1) body)

/-- Lower exhaustive, non-overlapping constructor equations to an ordinary body.
Use `check` to also check the resulting definition against the signature. -/
def lower (f : Equations) (s : Signature) (elim : Eliminator) : Except EquationError SpecFn := do
  let domain := RawTy.con elim.typeId f.typeArgs
  for branch in f.branches do
    unless elim.constructors.contains branch.constructor do
      throw (.unknownBranch branch.constructor)
  let mut handlers := Raw.const elim.operator (f.typeArgs ++ [f.result])
  let mut seen := []
  for id in elim.constructors do
    if seen.contains id then throw (.duplicateBranch id)
    seen := id :: seen
    let [branch] := f.branches.filter (·.constructor == id)
      | if f.branches.any (·.constructor == id) then throw (.duplicateBranch id)
        else throw (.missingBranch id)
    let args ← fields s f.typeArgs domain id
    let isRec := fun a => elim.kind == .fold && a == domain
    let body ← lowerBody f (args.reverse.map isRec) 0 branch.body
    let binders := args.map fun a => if isRec a then f.result else a
    handlers := .app handlers (binders.foldr Raw.lam body)
  return { id := f.id, typeParams := f.typeParams, args := [domain], result := f.result,
           body := .app handlers (.var 0), transparency := f.transparency }

/-- Check the generated term before admitting it as a specification function. -/
def check (f : Equations) (s : Signature) (elim : Eliminator) :
    Except EquationError (Σ src, Definition s src) := do
  let src ← f.lower s elim
  return ⟨src, ← (src.check s).mapError EquationError.typing⟩

end Equations
end Alaya
