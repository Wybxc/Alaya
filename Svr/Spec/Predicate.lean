import Svr.Spec.Assertion
import Alaya.Language.Basis

/-! Contract predicates use the same interpretation as mathematical proofs.
Translate a ghost definition to a native candidate and require the kernel
to identify it with the denotation of the checked definition. Only then
can that predicate enter an executable function's specification. -/
namespace Svr.Spec
open Svr.Semantics
open Svr.Rust
open Alaya
open Lean

structure Predicate where
  dependencies : List SpecFn
  definition : SpecFn
  deriving BEq, ToExpr

/-- The declared type and body are checked in the supplied library. HEq
also checks the candidate's type against the interpreted mathematical type. -/
def Represents {S : TypeSig} {M : TypeInterp S} (lib : Library M)
    (p : Predicate) {α : Type} (candidate : α) : Prop :=
  match lib.defineAll p.dependencies with
  | .error _ => False
  | .ok linked =>
    if p.definition.typeParams == 0 then
      match ({ p.definition with typeParams := 0 } : SpecFn).check linked.sig with
      | .error _ => False
      | .ok defn => HEq (closed linked.interp defn.term) candidate
    else False

inductive Clause where
  | spatial (view : SpatialFormula)
  | scalar (test : Scalar)
  | predicate (source : Predicate) (args : List Scalar)
  | neg (p : Clause)
  | both (p q : Clause)
  | either (p q : Clause)
  | equiv (p q : Clause)

namespace Clause

private def definitions : Clause → List Predicate
  | .scalar _ | .spatial _ => []
  | .predicate d _ => [d]
  | .neg p => p.definitions
  | .both p q | .either p q | .equiv p q => p.definitions ++ q.definitions

abbrev Bindings := List (Predicate × Lean.Expr)

/-- Distinct types can give different meanings to the same member name.
Share a check only when the entire definition is identical. -/
def bind (basis : Language.Basis) (root : Name) (clauses : List Clause) : MetaM Bindings := do
  let defs := (clauses.flatMap definitions).eraseDups
  if defs.isEmpty then return []
  let base ← Proof.Translation.ofEnvironment basis.env
  let mut entries := []
  for p in defs, i in [:defs.length] do
    let d := p.definition
    unless d.typeParams == 0 && d.result == .prop && d.args.all (· == .con "Int")
        && d.transparency == .transparent do
      throwError "{d.id} must be a transparent predicate on mathematical integers"
    match basis.env.base.defineAll p.dependencies with
    | .error e => throwError "invalid dependency of {d.id}: {Wire.diagnostic e}"
    | .ok linked =>
      if let .error e := d.check linked.sig then
        throwError "invalid predicate {d.id}: {Wire.diagnostic e}"
    let tr ← base.withDefinitions p.dependencies
    let .ok body := tr.term 0 [] d.expression | throwError "cannot interpret predicate {d.id}"
    let type ← Meta.mkAppM ``Represents #[mkConst basis.env.baseName, toExpr p, body]
    let value ← Meta.mkAppM ``HEq.refl #[body]
    let name := Name.num root i
    Language.addChecked (.thmDecl {name, levelParams := [], type, value})
    Language.audit [name]
    entries := (p, body) :: entries
  return entries

private def operand (s : Lean.Expr) (e : Scalar) : Lean.Expr :=
  mkApp2 (mkConst ``Scalar.eval) s (toExpr e)

def proposition (entries : Bindings) (eval : Scalar → Lean.Expr) : Clause → MetaM Lean.Expr
  | .spatial _ => throwError "spatial clauses must be outermost; combine them with sep or either"
  | .scalar e => Meta.mkEq (eval e) (toExpr (1 : Int))
  | .predicate p args => do
    let d := p.definition
    let some (_, body) := entries.find? (·.1 == p) | throwError "unknown predicate {d.id}"
    unless args.length == d.args.length do throwError "wrong argument count for {d.id}"
    return mkAppN body (args.toArray.map eval)
  | .neg p => do return mkNot (← p.proposition entries eval)
  | .both p q => do return mkAnd (← p.proposition entries eval) (← q.proposition entries eval)
  | .either p q => do return mkOr (← p.proposition entries eval) (← q.proposition entries eval)
  | .equiv p q => do return mkApp2 (mkConst ``Iff) (← p.proposition entries eval) (← q.proposition entries eval)

def conjunction (entries : Bindings) (clauses : List Clause) : MetaM Lean.Expr :=
  Meta.withLocalDeclD `s (mkConst ``Values) fun s => do
    let mut p := mkConst ``True
    for c in clauses.reverse do
      p := mkAnd (← c.proposition entries (operand s)) p
    Meta.mkLambdaFVars #[s] p

end Clause
end Svr.Spec
