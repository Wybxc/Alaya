import Svr.Spec.Public
import Svr.Spec.Predicate

/-! One interpretation for public mathematical clauses, fixed-field
footprints, and the implicit guarantees of the typed Rust ABI. -/
namespace Svr.Verification
open Lean Svr.Rust Svr.Semantics Svr.Spec

def partition (cs : List Clause) : MetaM (List Clause × Svr.Spec.Declaration) := do
  let mut plain := []
  let mut view := none
  for c in cs.reverse do
    match c with
    | .spatial p => view := some (match view with | none => p | some q => .sep p q)
    | _ => plain := c :: plain
  if let some p := view then
    if let .error err := p.check then throwError "{err}"
  return (plain,view)

private def clauses (bindings : Clause.Bindings) (cs : List Clause) :
    MetaM (Lean.Expr × Svr.Spec.Declaration) := do
  let (plain,view) ← partition cs
  return (← Clause.conjunction bindings plain,view)

/-- The typed ABI freezes every shared field, including for `fn` slots
and separately compiled declarations. The proof must still establish
these equalities on every return. They never depend on a host hint. -/
def postconditions (sg : Svr.Rust.Signature) (post : List Clause) : List Clause :=
  sg.frozen.foldr (fun (input,offset) clauses =>
    let out := sg.inputs.length + sg.resultWidth + offset
    let eq := Clause.scalar (.bin .eq (.slot out) (.slot input))
    eq :: clauses) post

/-- Providers and separately compiled clients have the same contract
interpreter. The kernel checks that each footprint fits the public ABI. -/
def specification (bindings : Clause.Bindings) (sg : Svr.Rust.Signature) (pre post : List Clause)
    (mode : Correctness) :
    MetaM Lean.Expr := do
  let (requires,before) ← clauses bindings pre
  let (ensures,after) ← clauses bindings (postconditions sg post)
  let spec := mkApp4 (mkConst ``PublicSpec.clauses) (toExpr sg) requires ensures (toExpr mode)
  if before.isNone && after.isNone then return spec
  unless Svr.Spec.Declaration.Fits sg.ownedTypes sg.tail before do
    throwError "spatial preconditions must select distinct, nonempty borrowed fields"
  unless Svr.Spec.Declaration.Fits sg.ownedTypes (finalSlots sg) after do
    throwError "spatial postconditions must select distinct, nonempty returned owner fields"
  let complete := mkApp3 (mkConst ``PublicSpec.withViews) spec (toExpr before) (toExpr after)
  let .forallE _ legal .. ← Meta.inferType complete | throwError "invalid footprint proof type"
  return mkApp complete (← Meta.mkDecideProof legal)

end Svr.Verification
