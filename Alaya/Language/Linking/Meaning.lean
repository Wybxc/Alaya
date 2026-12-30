import Alaya.Language.Linking.Archive

/-! A host may use a mathematical function directly, including one
parameterized by types and by a logic. Its native implementation has to
agree with the interpretation of the declared body at every instance. -/
namespace Alaya.Language.Archive
open Lean Alaya Alaya.Proof

def Represents {S : TypeSig} {M : TypeInterp S} (lib : Library M)
    (deps : List SpecFn) (d : SpecFn) (types : List Type) {α : Type} (candidate : α) : Prop :=
  match lib.defineAll deps with
  | .error _ => False
  | .ok linked =>
    match d.check linked.sig with
    | .error _ => False
    | .ok checked =>
      types.length = d.typeParams ∧
        HEq (denote linked.interp (pack d.typeParams types) Env.empty checked.term) candidate

/-- Interpret one direct export. Its proof, universally quantified over
type arguments, is checked synchronously before returning the term. -/
def Linked.meaning (m : Linked) (basis : Basis) (id : String) (out : Name) : MetaM Expr := do
  let some d := m.members.find? (·.id == id) | throwError "missing public definition {id}"
  unless d.transparency == .transparent do throwError "opaque definition {id}"
  let deps := m.imported ++ m.members.takeWhile (·.id != id)
  let tr ← (← Translation.ofEnvironment basis.env).withDefinitions (deps ++ [d])
  let some fn := tr.constants[id]? | throwError "missing interpretation for {id}"
  let vars := (Array.range d.typeParams).map (fun _ => (Name.mkSimple "A", fun _ => pure (mkSort .one)))
  Meta.withLocalDeclsD vars fun args => do
    let candidate := mkAppN fn args
    let types ← Meta.mkListLit (mkSort .one) args.toList
    let goal ← Meta.mkAppM ``Represents
      #[mkConst basis.env.baseName, toExpr deps, toExpr d, types, candidate]
    let eq ← Meta.mkEqRefl (mkNatLit d.typeParams)
    let proof ← Meta.mkAppM ``And.intro #[eq, ← Meta.mkAppM ``HEq.refl #[candidate]]
    let type ← Meta.mkForallFVars args goal
    let value ← Meta.mkLambdaFVars args proof
    addChecked (.thmDecl {name := out, levelParams := [], type, value})
    audit [out]
    return fn

end Alaya.Language.Archive
