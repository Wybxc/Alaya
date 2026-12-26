import Alaya.Proof.Kernel.Validate

/-! Versioned claim, proof and catalog formats. Certificates contain neither
a library nor an allowlist. Syntax trees reuse the existing term codec. -/

namespace Alaya.Proof.Protocol
open Lean
open Alaya.Wire (encodeTy encodeTerm decodeTy decodeTerm)

def claimVersion := "alaya/claim/1"
def certificateVersion := "alaya/certificate/1"
def catalogVersion := "alaya/catalog/1"

private def tuple (fields : List Json) := Json.arr fields.toArray
private def list (j : Json) := j.getArr?.map Array.toList
private def types (j : Json) : Except String (List RawTy) := do (← list j).mapM decodeTy
private def terms (j : Json) : Except String (List Raw) := do (← list j).mapM decodeTerm

private def fields (obj : Json) (names : List String) : Except String Unit := do
  for (key, _) in (← obj.getObj?) do
    unless names.contains key do throw s!"unknown field {key}"

private def version (j : Json) (expected : String) : Except String Unit := do
  let actual ← (← j.getObjVal? "format").getStr?
  unless actual == expected do throw s!"unsupported format {actual}, expected {expected}"

def encodeDefinition (f : SpecFn) : Json := Json.mkObj [
  ("id", f.id), ("params", toJson f.typeParams), ("args", tuple (f.args.map encodeTy)),
  ("result", encodeTy f.result), ("body", encodeTerm f.body),
  ("transparency", if f.transparency == .opaque then "opaque" else "transparent")]

def decodeDefinition (j : Json) : Except String SpecFn := do
  fields j ["id", "params", "args", "result", "body", "transparency"]
  let id ← (← j.getObjVal? "id").getStr?
  let transparency ← match ← (← j.getObjVal? "transparency").getStr? with
    | "transparent" => pure Transparency.transparent
    | "opaque" => pure Transparency.opaque
    | x => throw s!"definition {id}: unknown transparency {x}"
  return ⟨id, ← (← j.getObjVal? "params").getNat?, ← types (← j.getObjVal? "args"),
    ← decodeTy (← j.getObjVal? "result"), ← decodeTerm (← j.getObjVal? "body"), transparency⟩

def encodeClaim (c : Claim) : Json := Json.mkObj [
  ("format", claimVersion), ("name", c.name),
  ("definitions", tuple (c.definitions.map encodeDefinition)), ("allowed", toJson c.allowed),
  ("params", toJson c.params), ("vars", tuple (c.context.vars.map encodeTy)),
  ("hypotheses", tuple (c.context.hypotheses.map encodeTerm)), ("target", encodeTerm c.target)]

def decodeClaim (j : Json) : Except String Claim := do
  version j claimVersion
  fields j ["format", "name", "definitions", "allowed", "params", "vars", "hypotheses", "target"]
  let name ← (← j.getObjVal? "name").getStr?
  let defs ← (← list (← j.getObjVal? "definitions")).mapM decodeDefinition
  let allowed ← (← list (← j.getObjVal? "allowed")).mapM Json.getStr?
  let ctx := LocalContext.mk (← types (← j.getObjVal? "vars")) (← terms (← j.getObjVal? "hypotheses"))
  return ⟨name, defs, allowed, ← (← j.getObjVal? "params").getNat?, ctx,
    ← decodeTerm (← j.getObjVal? "target")⟩

private def encodeScope (s : Scope) : Json :=
  match s.extension with
  | .variableOf a => tuple [toJson s.parent, "var", encodeTy a]
  | .assumption p => tuple [toJson s.parent, "assume", encodeTerm p]

private def decodeScope (j : Json) : Except String Scope := do
  match ← list j with
  | [parent, .str "var", a] => return ⟨← parent.getNat?, .variableOf (← decodeTy a)⟩
  | [parent, .str "assume", p] => return ⟨← parent.getNat?, .assumption (← decodeTerm p)⟩
  | _ => throw "invalid scope"

private def encodeRule : Inference → Json
  | .fact id ts => tuple ["fact", id, tuple (ts.map encodeTy)]
  | .hyp i => tuple ["hyp", toJson i]
  | .weaken i => tuple ["weaken", toJson i]
  | .intro i => tuple ["intro", toJson i]
  | .specialize i args => tuple ["specialize", toJson i, tuple (args.map encodeTerm)]
  | .apply i j => tuple ["apply", toJson i, toJson j]
  | .pair i j => tuple ["pair", toJson i, toJson j]
  | .first i => tuple ["first", toJson i]
  | .second i => tuple ["second", toJson i]
  | .witness goal x i => tuple ["witness", encodeTerm goal, encodeTerm x, toJson i]
  | .casesExists i j result => tuple ["casesExists", toJson i, toJson j, encodeTerm result]
  | .refl t => tuple ["refl", encodeTerm t]
  | .symm i => tuple ["symm", toJson i]
  | .trans i j => tuple ["trans", toJson i, toJson j]
  | .congr i j => tuple ["congr", toJson i, toJson j]
  | .funext i => tuple ["funext", toJson i]
  | .rewrite i dir path left right => tuple ["rewrite", toJson i,
      if dir == .forward then "forward" else "backward",
      tuple (path.map fun e => if e == .fn then "fn" else "arg"), encodeTerm left, encodeTerm right]
  | .transport i j => tuple ["transport", toJson i, toJson j]
  | .convert goal i budget => tuple ["convert", encodeTerm goal, toJson i, toJson budget]
  | .beta i fuel => tuple ["beta", toJson i, toJson fuel]
  | .unfold id goal i => tuple ["unfold", id, encodeTerm goal, toJson i]

private def edge : Json → Except String Edge
  | .str "fn" => .ok .fn
  | .str "arg" => .ok .arg
  | _ => .error "unknown path edge"

private def direction : String → Except String Direction
  | "forward" => .ok .forward
  | "backward" => .ok .backward
  | _ => .error "invalid rewrite direction"

private def decodeRule (j : Json) : Except String Inference := do
  match ← list j with
  | [.str "fact", .str id, ts] => return .fact id (← types ts)
  | [.str "hyp", i] => return .hyp (← i.getNat?)
  | [.str "weaken", i] => return .weaken (← i.getNat?)
  | [.str "intro", i] => return .intro (← i.getNat?)
  | [.str "specialize", i, args] => return .specialize (← i.getNat?) (← terms args)
  | [.str "apply", i, k] => return .apply (← i.getNat?) (← k.getNat?)
  | [.str "pair", i, k] => return .pair (← i.getNat?) (← k.getNat?)
  | [.str "first", i] => return .first (← i.getNat?)
  | [.str "second", i] => return .second (← i.getNat?)
  | [.str "witness", goal, x, i] => return .witness (← decodeTerm goal) (← decodeTerm x) (← i.getNat?)
  | [.str "casesExists", i, k, p] => return .casesExists (← i.getNat?) (← k.getNat?) (← decodeTerm p)
  | [.str "refl", t] => return .refl (← decodeTerm t)
  | [.str "symm", i] => return .symm (← i.getNat?)
  | [.str "trans", i, k] => return .trans (← i.getNat?) (← k.getNat?)
  | [.str "congr", i, k] => return .congr (← i.getNat?) (← k.getNat?)
  | [.str "funext", i] => return .funext (← i.getNat?)
  | [.str "rewrite", i, .str dir, path, l, r] =>
    return .rewrite (← i.getNat?) (← direction dir) (← (← list path).mapM edge)
      (← decodeTerm l) (← decodeTerm r)
  | [.str "transport", i, j] => return .transport (← i.getNat?) (← j.getNat?)
  | [.str "convert", goal, i, budget] => return .convert (← decodeTerm goal) (← i.getNat?) (← budget.getNat?)
  | [.str "beta", i, budget] => return .beta (← i.getNat?) (← budget.getNat?)
  | [.str "unfold", .str id, goal, i] => return .unfold id (← decodeTerm goal) (← i.getNat?)
  | _ => throw "unknown proof tag or wrong field count"

def encodeCertificate (c : Certificate) : Json := Json.mkObj [
  ("format", certificateVersion), ("scopes", .arr (c.scopes.map encodeScope)),
  ("steps", .arr (c.steps.map fun s => tuple [toJson s.scope, encodeRule s.rule])),
  ("conclusion", toJson c.conclusion)]

private def decodeStep (j : Json) : Except String Step := do
  let [scope, rule] ← list j | throw "expected [scope, rule]"
  return ⟨← scope.getNat?, ← decodeRule rule⟩

def decodeCertificate (j : Json) : CheckedResult Certificate := do
  let (ss, ps, endId) ← (do
    version j certificateVersion
    fields j ["format", "scopes", "steps", "conclusion"]
    pure (← list (← j.getObjVal? "scopes"), ← list (← j.getObjVal? "steps"),
      ← (← j.getObjVal? "conclusion").getNat?)).mapError fun e => ⟨"protocol", e, none, none⟩
  let mut scopes := #[]
  for s in ss do
    let scope ← (decodeScope s).mapError fun e => ⟨"protocol", e, none, some (scopes.size + 1)⟩
    scopes := scopes.push scope
  let mut steps := #[]
  for p in ps do
    let step ← (decodeStep p).mapError fun e => ⟨"protocol", e, some steps.size, none⟩
    steps := steps.push step
  return ⟨scopes, steps, endId⟩

def catalog (env : Alaya.Proof.Environment) : Json := Json.mkObj [
  ("format", catalogVersion),
  ("types", tuple (env.types.map fun d => Json.mkObj [("id", d.id), ("arity", toJson d.arity)])),
  ("constants", tuple (env.base.sig.consts.map fun d => Json.mkObj [
    ("id", d.id), ("params", toJson d.scheme.params), ("type", encodeTy d.scheme.body.erase)])),
  ("rules", tuple (env.rules.map fun r => Json.mkObj [
    ("id", r.id), ("params", toJson r.params), ("statement", encodeTerm r.statement)]))]

def report (e : Diagnostic) : Json := Json.mkObj [
  ("ok", false), ("phase", e.phase), ("message", e.message),
  ("step", toJson e.step), ("scope", toJson e.scope)]

end Alaya.Proof.Protocol
