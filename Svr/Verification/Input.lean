import Svr.VC.Point
import Svr.Verification.Evidence
import Svr.Spec.Predicate
import Svr.Spec.ReturnedView

/-! Decode the closed wire syntax. This stage neither explores the CFG nor
infers contracts, selects implementations or constructs Lean terms. -/
namespace Svr.Verification
open Svr.Rust Svr.VC
open Alaya
open Svr.Spec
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

private def expression (limit : Nat) : Nat → Json → Except String Scalar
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

private def point (j : Json) : Except String Point := do
  let [b,i] ← arr j | throw "invalid MIR point"
  return ⟨← b.getNat?, ← i.getNat?⟩

private def place (j : Json) : Except String Place := do
  if let .ok k := j.getNat? then return ⟨none, k⟩
  let [.str "deref", h, offset] ← arr j | throw "invalid MIR place"
  return ⟨some (← h.getNat?), ← offset.getNat?⟩

private def operand : Nat → Json → Except String Operand
  | 0, _ => throw "operand too deep"
  | fuel+1, j => do
    match ← arr j with
    | [.str "int", n] => return .num (← number n)
    | [.str "slot", k] => return .read ⟨none, ← k.getNat?⟩
    | [.str "deref", _, _] => return .read (← place j)
    | [.str key, a, b] => return .bin (← op key) (← operand fuel a) (← operand fuel b)
    | _ => throw "invalid MIR operand"

private def argument (j : Json) : Except String Argument := do
  if let [.str "mut", h, w] ← arr j then return .mutable (← h.getNat?) (← w.getNat?)
  return .value (← operand 128 j)

private def destination (j : Json) : Except String Destination := do
  if let .ok [.str "ref", h] := arr j then return .reference (← h.getNat?)
  return .value (← place j)

private def statement (j : Json) : Except String Statement := do
  match ← arr j with
  | [.str "nop"] => return .nop
  | [.str "marker", i, visible] => return .marker (← i.getNat?) (← many place visible)
  | [.str "assign", dst, values] => return .assign (← place dst) (← many (operand 128) values)
  | [.str "borrow", i, dst, src, w] =>
    return .borrow (← i.getNat?) (← dst.getNat?) (← place src) (← w.getNat?)
  | [.str "raw", dst, src] => return .raw (← dst.getNat?) (← place src)
  | [.str "recover", src, dst] => return .recover (← src.getNat?) (← dst.getNat?)
  | [.str "transfer", src, dst] => return .transfer (← src.getNat?) (← dst.getNat?)
  | _ => throw "invalid MIR statement"

private def alternative (j : Json) : Except String (Int × Nat) := do
  let [test, target] ← arr j | throw "invalid switch case"
  let [.str "int", n] ← arr test | throw "expected a constant switch key"
  return (← number n, ← target.getNat?)

private def terminator (j : Json) : Except String Terminator := do
  match ← arr j with
  | [.str "return"] => return .ret
  | [.str "unreachable"] => return .unreachable
  | [.str "goto", target] => return .jump (← target.getNat?)
  | [.str "assert", p, target] => return .assert (← operand 128 p) (← target.getNat?)
  | [.str "switch", v, cases, fallback] =>
    let alternatives ← many alternative cases
    unless (alternatives.map Prod.fst).Nodup do throw "duplicate switch case"
    return .switch (← operand 128 v) alternatives (← fallback.getNat?)
  | [.str "call", i, args, dest, target] =>
    return .call (← i.getNat?) (← many argument args) (← destination dest) (← target.getNat?)
  | _ => throw "invalid MIR terminator"

private def block (j : Json) : Except String BasicBlock := do
  fields j ["statements","terminator"]
  return ⟨← many statement (← j.getObjVal? "statements"), ← terminator (← j.getObjVal? "terminator")⟩

private def root (j : Json) : Except String Root := do
  let [h, b, w] ← arr j | throw "invalid reference input"
  return ⟨← h.getNat?, ← b.getNat?, ← w.getNat?⟩

private def loan (j : Json) : Except String Loan := do
  fields j ["id","region","issued","ends","activation"]
  return ⟨← (← j.getObjVal? "id").getNat?, ← (← j.getObjVal? "region").getNat?,
    ← point (← j.getObjVal? "issued"), ← opt point (← j.getObjVal? "activation"),
    ← many point (← j.getObjVal? "ends")⟩

private def step (j : Json) : Except String (Option Operand × Svr.VC.Request) := do
  let [p, how] ← arr j | throw "invalid proof step"
  let goal ← opt (operand 128) p
  match how with
  | .str "auto" => return (goal, .auto)
  | .str "hole" => return (goal, .hole)
  | _ =>
    if let [.str "rule", .str name, args, premises] ← arr how then
      return (goal, .rule name (← many (operand 128) args) (← many (opt (operand 128)) premises))
    let [.str "exact", fact] ← arr how | throw "invalid inline evidence"
    return (goal, .exact (← operand 128 fact))

private def script (j : Json) : Except String Script := do
  let [.str "proof", p, steps] ← arr j | throw "invalid proof at MIR point"
  return ⟨← point p, ← many step steps⟩

private def graph (inputs outputs locals : List Range) (j : Json) : Except String CFG := do
  fields j ["blocks","loans","roots","returns_ref"]
  let layout : Layout := ⟨inputs, outputs, ← many root (← j.getObjVal? "roots"),
    ← (← j.getObjVal? "returns_ref").getBool?⟩
  return ⟨layout, locals, ← many block (← j.getObjVal? "blocks"), ← many loan (← j.getObjVal? "loans")⟩

/-- Compiler identities belong to the link step only. A standalone
client contains executable code, its declared clauses and proof points. -/
structure Procedure where
  label : String
  cfg : CFG
  proofs : List Script
  requires : List Clause
  ensures : List Clause
  uses : List Application
  contract : Json
  applications : Json

structure Item extends Procedure where
  identity : String
  imports : List String
  evidence : Json

structure Slot where
  layout : Layout
  requires : List Clause
  ensures : List Clause
  view : Option Selection
  description : Json

structure Client where
  code : Procedure
  slots : List Slot

structure Clients where
  libraries : List (String × Json)
  clients : List Client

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

private def definitionId (j : Json) : Except String String := do
  let s ← j.getStr?
  unless s.length == 32 && s.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw "invalid rustc definition identity"
  return s


private def procedureFields := ["name","inputs","outputs","locals","requires","ensures","using","body","proofs"]

private def procedure (f : Json) : Except String Procedure := do
  let name ← (← f.getObjVal? "name").getStr?
  if name.isEmpty then throw "empty function name"
  let inputs ← many bounds (← f.getObjVal? "inputs")
  let outputs ← many bounds (← f.getObjVal? "outputs")
  let locals ← many bounds (← f.getObjVal? "locals")
  let pre ← many (clause inputs.length 128) (← f.getObjVal? "requires")
  let post ← many (clause (inputs.length + outputs.length) 128) (← f.getObjVal? "ensures")
  let apps ← f.getObjVal? "using"
  let uses ← many (application inputs.length) apps
  let body ← f.getObjVal? "body"
  let cfg ← graph inputs outputs locals body
  let scripts ← many script (← f.getObjVal? "proofs")
  let contract := Json.mkObj [
    ("inputs", ← f.getObjVal? "inputs"), ("outputs", ← f.getObjVal? "outputs"),
    ("roots", ← body.getObjVal? "roots"), ("returns_ref", ← body.getObjVal? "returns_ref"),
    ("requires", ← f.getObjVal? "requires"), ("ensures", ← f.getObjVal? "ensures")]
  return ⟨name, cfg, scripts, pre, post, uses, contract, apps⟩

private def header (j : Json) (key : String) : Except String (List (String × Json)) := do
  fields j ["format","libraries",key]
  unless (← j.getObjVal? "format") == .str "svr/program/2" do throw "wrong program version"
  let libraries ← many library (← j.getObjVal? "libraries")
  unless (libraries.map Prod.fst).Nodup do throw "duplicate proof module"
  return libraries

private def validate (libs : List (String × Json)) (fs : List Procedure) : Except String Unit := do
  if fs.isEmpty then throw "empty program"
  unless (fs.map Procedure.label).Nodup do throw "duplicate function"
  let used := (fs.flatMap Procedure.uses).map Application.owner
  unless libs.all (fun lib => used.contains lib.1) do throw "unused proof module"

def decode (data : String) : Except String Bundle := do
  let j ← Json.parse data
  let libraries ← header j "functions"
  let mut seen : List Item := []
  for f in ← arr (← j.getObjVal? "functions") do
    fields f (["identity","imports","evidence"] ++ procedureFields)
    let id ← definitionId (← f.getObjVal? "identity")
    if seen.any (·.identity == id) then throw "duplicate rustc definition identity"
    let imports ← many definitionId (← f.getObjVal? "imports")
    unless imports.Nodup do throw "duplicate call slot"
    let evidence ← f.getObjVal? "evidence"
    seen := ⟨← procedure f, id, imports, evidence⟩ :: seen
  let functions := seen.reverse
  validate libraries (functions.map Item.toProcedure)
  return ⟨libraries, functions⟩

/-- Public interfaces for standalone client proofs use exactly the same
closed syntax as the slot descriptions in a checked program. -/
def slot (j : Json) : Except String Slot := do
  let keys := ["inputs", "outputs", "roots", "returns_ref", "requires", "ensures"]
  let view ← match j.getObjVal? "view" with
    | .error _ => do fields j keys; pure none
    | .ok v => do
      fields j ("view" :: keys)
      match v with
      | .str "first" => pure (some Selection.first)
      | .str "maximum" => pure (some Selection.maximum)
      | _ => throw "unknown public view"
  let layout : Layout := ⟨← many bounds (← j.getObjVal? "inputs"),
    ← many bounds (← j.getObjVal? "outputs"), ← many root (← j.getObjVal? "roots"),
    ← (← j.getObjVal? "returns_ref").getBool?⟩
  let pre ← many (clause layout.inputs.length 128) (← j.getObjVal? "requires")
  let post ← many (clause (layout.inputs.length + layout.outputs.length) 128) (← j.getObjVal? "ensures")
  if view.isSome then
    let [ty, _] := layout.inputs | throw "expected a pair view"
    let [r] := layout.roots | throw "expected a single owner"
    unless layout == pairLayout ty r.holder && pre.isEmpty && post.isEmpty do
      throw "unexpected layout or private clauses on a public view"
  return ⟨layout, pre, post, view, j⟩

def decodeClients (data : String) : Except String Clients := do
  let j ← Json.parse data
  let libraries ← header j "clients"
  let clients ← (← arr (← j.getObjVal? "clients")).mapM fun f => do
    fields f ("slots" :: procedureFields)
    return Client.mk (← procedure f) (← many slot (← f.getObjVal? "slots"))
  validate libraries (clients.map Client.code)
  return ⟨libraries, clients⟩

end Input
end Svr.Verification
