import Alaya.Program.Run
import Alaya.Program.Evidence
import Alaya.Program.Predicate

/-! Closed MIR programs are data, never Lean source. The only generated
declarations are proofs of the fixed denotation from Program.Pure. -/
namespace Alaya.Program.Pure
open Lean Lean.Elab Alaya.Language.Codec

namespace Input

private def number (j : Json) : Except String Int := do
  let some n := (← j.getStr?).toInt? | throw "expected decimal integer"
  return n

private def bounds (j : Json) : Except String Range := do
  let [l, h] ← arr j | throw "expected scalar range"
  let lo ← number l
  let hi ← number h
  unless lo ≤ hi do throw "empty scalar range"
  return ⟨lo, hi⟩

private def op : String → Except String Op
  | "add" => .ok .add
  | "sub" => .ok .sub
  | "mul" => .ok .mul
  | "eq" => .ok .eq
  | "ne" => .ok .ne
  | "lt" => .ok .lt
  | "le" => .ok .le
  | "and" => .ok .and
  | "or" => .ok .or
  | key => .error s!"unknown scalar operation {key}"

private def expression (limit : Nat) : Nat → Json → Except String Expr
  | 0, _ => throw "expression too deep"
  | fuel+1, j => do
    match ← arr j with
    | [.str "int", n] => return .num (← number n)
    | [.str "slot", k] =>
      let i ← k.getNat?
      unless i < limit do throw s!"invalid operand {i}"
      return .slot i
    | [.str key, a, b] =>
      return .bin (← op key) (← expression limit fuel a) (← expression limit fuel b)
    | _ => throw "invalid scalar expression"

/-- Only clauses may contain ghost calls. MIR and theorem arguments use
the scalar expression decoder, which has no predicate or proof instruction. -/
private def clause (limit : Nat) : Nat → Json → Except String Clause
  | 0, _ => throw "contract clause too deep"
  | fuel+1, j => do
    let sub := clause limit fuel
    match ← arr j with
    | [.str "predicate", defs, args] =>
      let ds ← many Proof.Protocol.decodeDefinition defs
      let some d := ds.getLast? | throw "empty predicate"
      return .predicate ⟨ds.dropLast, d⟩ (← many (expression limit fuel) args)
    | [.str "not", p] => return .neg (← sub p)
    | [.str "and", p, q] => return .both (← sub p) (← sub q)
    | [.str "or", p, q] => return .either (← sub p) (← sub q)
    | [.str "iff", p, q] => return .equiv (← sub p) (← sub q)
    | _ => return .scalar (← expression limit (fuel+1) j)

structure Layout where
  inputs : List Range
  outputs : List Range

private structure Frame where
  result : Nat
  slots : List Range
  library : List Layout

private def code (ctx : Frame) : Nat → Json → Except String Code
  | 0, _ => throw "program too deep"
  | fuel+1, j => do
    let e := expression ctx.slots.length 128
    let next := code ctx fuel
    match ← arr j with
    | [.str "return"] => return .ret ctx.result
    | [.str "unreachable"] => return .fail
    | [.str "assign", k, list, tail] =>
      let base ← k.getNat?
      let xs ← many e list
      unless base + xs.length ≤ ctx.slots.length do throw "invalid assignment destination"
      return .assign base ((ctx.slots.drop base).take xs.length) xs (← next tail)
    | [.str "assert", p, tail] => return .guard (← e p) (← next tail)
    | [.str "branch", p, yes, no] => return .branch (← e p) (← next yes) (← next no)
    | [.str "call", idx, list, k, tail] =>
      let target ← idx.getNat?
      let some sig := ctx.library[target]? | throw "unknown, recursive or forward call"
      let base ← k.getNat?
      let args ← many e list
      unless args.length == sig.inputs.length &&
          ((ctx.slots.drop base).take sig.outputs.length) == sig.outputs do
        throw "incompatible call signature"
      return .call target args base sig.outputs.length (← next tail)
    | _ => throw "invalid program instruction"

structure Item extends Layout where
  label : String
  requires : List Clause
  ensures : List Clause
  body : Code
  uses : List Application

def Item.signature (f : Item) (bindings : Clause.Bindings) : MetaM Lean.Expr := do
  return mkApp4 (mkConst ``Signature.mk) (toExpr f.inputs) (toExpr f.outputs)
    (← Clause.conjunction bindings f.requires) (← Clause.conjunction bindings f.ensures)

structure Bundle where
  libraries : List (String × Json)
  functions : List Item

private def library (j : Json) : Except String (String × Json) := do
  let [.str owner, archive] ← arr j | throw "invalid program proof module"
  let path := owner.splitOn "::"
  unless path.length ≥ 2 && path.all (!·.isEmpty) do throw "invalid proof module path"
  return (owner, archive)

private def application (limit : Nat) (j : Json) : Except String Application := do
  let [.str owner, .str id, args, expected] ← arr j | throw "invalid theorem application"
  if id.isEmpty || id.contains "::" then throw "expected a local theorem name"
  return ⟨owner, id, ← many (expression limit 128) args, ← opt law expected⟩

def decode (data : String) : Except String Bundle := do
  let j ← Json.parse data
  fields j ["format","libraries","functions"]
  unless (← j.getObjVal? "format") == .str "alaya/pure/1" do throw "wrong program version"
  let libraries ← many library (← j.getObjVal? "libraries")
  let owners := libraries.map Prod.fst
  unless owners.Nodup do throw "duplicate proof module"
  let mut seen : List Item := []
  for f in ← arr (← j.getObjVal? "functions") do
    fields f ["name","inputs","outputs","locals","requires","ensures","using","body"]
    let name ← (← f.getObjVal? "name").getStr?
    if name.isEmpty || seen.any (·.label == name) then throw "invalid or duplicate function"
    let inputs ← many bounds (← f.getObjVal? "inputs")
    let outputs ← many bounds (← f.getObjVal? "outputs")
    let locals ← many bounds (← f.getObjVal? "locals")
    let pre ← many (clause inputs.length 128) (← f.getObjVal? "requires")
    let post ← many (clause (inputs.length + outputs.length) 128) (← f.getObjVal? "ensures")
    if post.isEmpty then throw s!"{name} needs a postcondition"
    let uses ← many (application inputs.length) (← f.getObjVal? "using")
    let frame : Frame := ⟨inputs.length, inputs ++ outputs ++ locals, seen.map Item.toLayout⟩
    let body ← code frame 1024 (← f.getObjVal? "body")
    seen := seen ++ [⟨⟨inputs, outputs⟩, name, pre, post, body, uses⟩]
  if seen.isEmpty then throw "empty program"
  let used := (seen.flatMap Item.uses).map Application.owner
  unless owners.all used.contains do throw "unused proof module"
  return ⟨libraries, seen⟩

end Input

private def install (name : Name) (value : Lean.Expr) : Term.TermElabM Lean.Expr := do
  let type ← Meta.inferType value
  Language.addChecked (.defnDecl {name, levelParams := [], type, value, hints := .abbrev, safety := .safe})
  return mkConst name

-- A registered symbol refers to Int.le or Int.lt directly. Omega
-- recognizes the overloaded relations that appear in program conditions.
private theorem le_iff (a b : Int) : Int.le a b ↔ a ≤ b := Iff.rfl
private theorem lt_iff (a b : Int) : Int.lt a b ↔ a < b := Iff.rfl

/-- The solver can only propose a term of the already constructed goal.
Each previous declaration must pass both the kernel and axiom audit before
its contract can be used in this environment. -/
def verify (basis : Language.Basis) (bundle : Input.Bundle) : Term.TermElabM Json := do
  let imports ← checkImports basis ((← getCurrNamespace) ++ `AlayaProof) bundle.libraries
  let bindings ← Clause.bind basis ((← getCurrNamespace) ++ `AlayaPredicate)
    (bundle.functions.flatMap fun f => f.requires ++ f.ensures)
  let mut providers := []
  let mut linked := mkConst ``Linked.empty
  let mut results := #[]
  for f in bundle.functions do
    let label := f.label
    let lib ← Meta.mkListLit (mkConst ``Provider) providers
    let signature ← f.signature bindings
    let body := mkApp2 (mkConst ``Function.mk) signature (toExpr f.body)
    let goal := mkApp2 (mkConst ``Function.Correct) body lib
    -- The label is a single component beneath our namespace. No lookup
    -- of an existing Lean declaration is performed with a supplied name.
    let name := Name.str ((← getCurrNamespace) ++ `checked) label
    let term ← `(by
      unfold Function.Assisted
      intro s facts h
      simp [Alaya.Logic.implies, le_iff, lt_iff, Signature.contract, Code.denote,
        Expr.eval, Op.apply, fits, bit, update, values, Contract.call, wp_branch, wp_establish,
        wp_return, wp_fail, wp_call] at facts h ⊢
      <;> (repeat' first | apply And.intro | intro) <;> omega)
    try
      let (facts, evidence) ← factsFor imports f.uses
      let assisted := mkApp3 (mkConst ``Function.Assisted) body lib facts
      let solution ← Term.withoutErrToSorry do
        let p ← Term.elabTermEnsuringType term assisted
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars p
      let proof := mkApp5 (mkConst ``Function.close) body lib facts evidence solution
      if let some err := (← Core.getMessageLog).toList.find? (·.severity == .error) then
        throwError "{err.data}"
      if proof.hasSorry || proof.hasMVar then
        throwError "a verification condition is not proved"
      let d := Declaration.thmDecl {name, levelParams := [], type := goal, value := proof}
      Language.addChecked d
      Alaya.Language.audit [name]
      -- Keep the implementation and its environment behind the declaration.
      -- Later clients receive only the checked contract and its validity.
      let witness := mkApp3 (mkConst ``Function.valid) body lib (mkConst name)
      let publicName := name ++ `valid
      let promise := mkApp (mkConst ``Signature.contract) signature
      let valid ← Meta.mkAppM ``Contract.Valid #[promise]
      Language.addChecked (.thmDecl {name := publicName, levelParams := [], type := valid, value := witness})
      -- Close the same call graph over actual executable bodies. Its
      -- total-correctness proof is a consequence of the modular check.
      let run ← install (name ++ `run) (mkApp3 (mkConst ``Function.run) lib body linked)
      let spec := mkApp2 (mkConst ``Implements) promise run
      let proof := mkApp4 (mkConst ``Function.implements) lib body linked (mkConst name)
      let meets := name ++ `implements
      Language.addChecked (.thmDecl {name := meets, levelParams := [], type := spec, value := proof})
      linked ← install (name ++ `linked)
        (mkApp4 (mkConst ``Linked.add) lib linked body (mkConst name))
      Alaya.Language.audit [publicName, meets]
      providers := providers ++ [mkApp2 (mkConst ``Provider.mk) signature (mkConst publicName)]
      results := results.push (Json.str label)
    catch e =>
      throwError "contract verification failed for {label}\n{e.toMessageData}"
  return Json.mkObj [("ok", true), ("checked", .arr results)]

/-- Install checked contracts in the current namespace using the project's
own interpretation. The file is relative to the importing Lean source. -/
def checkFile (basis : Language.Basis) (file : String) : Command.CommandElabM Unit := do
  let path := ((System.FilePath.mk (← getFileName)).parent.getD ".") / file
  let program ← match Input.decode (← IO.FS.readFile path) with
    | .ok p => pure p
    | .error e => throwError "invalid Alaya program: {e}"
  let result ← Command.liftTermElabM (verify basis program)
  IO.println result.compress

elab "#alaya_program " file:str : command =>
  checkFile Language.Standard.profile file.getString

end Alaya.Program.Pure
