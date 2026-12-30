import Alaya.Language.Planning.Plan
import Alaya.Language.Evidence.ExpressionWire

namespace Alaya.Language
open Lean Alaya Alaya.Proof
open Alaya.Wire (decodeTy decodeTerm encodeTy encodeTerm)

structure Book where
  moduleId : String
  exports : List String
  programs : List Program

namespace Codec

def fields (j : Json) (keys : List String) : Except String Unit := do
  let obj ← j.getObj?
  for (k, _) in obj do
    unless keys.contains k do throw s!"protocol: unknown field {k}"
  for k in keys do
    unless obj.contains k do throw s!"protocol: missing {k}"

def arr (j : Json) : Except String (List Json) := do return (← j.getArr?).toList

def many (parse : Json → Except String α) (j : Json) := do (← arr j).mapM parse

def opt (parse : Json → Except String α) : Json → Except String (Option α)
  | .null => pure none
  | j => some <$> parse j

def named (parse : Json → Except String α) (j : Json) : Except String (String × α) := do
  let [n, v] ← arr j | throw "protocol: expected [name, value]"
  return (← n.getStr?, ← parse v)

def site (j : Json) : Except String Site := do
  let [ln, col] ← arr j | throw "protocol: expected location"
  return ⟨← ln.getNat?, ← col.getNat?⟩

def hint (j : Json) : Except String Hint := do
  let solver :: policy :: rest ← arr j | throw "protocol: expected solver and policy"
  let proofs ← match rest with
    | [] => pure []
    | [es] => many Alaya.Evidence.Codec.decode es
    | _ => throw "protocol: expected one evidence list"
  if policy == .str "linked" then return ⟨← solver.getStr?, none, proofs, true⟩
  return ⟨← solver.getStr?, ← opt (many Json.getStr?) policy, proofs, false⟩

def invocation (j : Json) : Except String Invocation := do
  let [id, ts, args] ← arr j | throw "protocol: expected reference"
  return ⟨← id.getStr?, ← many decodeTy ts, ← many decodeTerm args⟩

def law (j : Json) : Except String Law := do
  fields j ["id", "params", "args", "requires", "result", "ensures", "decreases"]
  return {
    id := ← (← j.getObjVal? "id").getStr?, params := ← (← j.getObjVal? "params").getNat?
    args := ← many (named decodeTy) (← j.getObjVal? "args")
    requires := ← many (named decodeTerm) (← j.getObjVal? "requires")
    result := ← opt decodeTy (← j.getObjVal? "result")
    ensures := ← decodeTerm (← j.getObjVal? "ensures")
    decreases := ← opt Json.getNat? (← j.getObjVal? "decreases") }

def split (j : Json) : Except String Split := do
  match (← j.getObj?).toList with
  | [("value", x)] => return .value (← decodeTerm x)
  | [("cover", c)] =>
    let r :: n :: rest ← arr c | throw "protocol: expected cover"
    let h ← match rest with
      | [] => pure ({} : Hint)
      | [v] => hint v
      | _ => throw "protocol: malformed cover evidence"
    return .cover (← invocation r) (← n.getNat?) h
  | _ => throw "protocol: invalid eliminator"

def code : Nat → Json → Except String Code
  | 0, _ => throw "protocol: program too deep"
  | n+1, j => do
    let [(op, args)] := (← j.getObj?).toList | throw "protocol: expected one instruction"
    match op, ← arr args with
    | "contract", [s, h] => return .contract (← site s) (← hint h)
    | "restrict", [s, ids, body] =>
      return .restrict (← site s) (← many Json.getStr? ids) (← code n body)
    | "conclude", [s, h] => return .conclude (← site s) (← hint h)
    | "ret", [s, x, h] => return .ret (← site s) (← opt decodeTerm x) (← hint h)
    | "let", [s, x, k] => return .letE (← site s) (← decodeTerm x) (← code n k)
    | "unpack", [s, name, p, h, k] =>
      return .unpack (← site s) (← name.getStr?) (← decodeTerm p) (← hint h) (← code n k)
    | "establish", [s, name, p, h, k] =>
      return .establish (← site s) (← name.getStr?) (← decodeTerm p) (← hint h) (← code n k)
    | "invoke", [s, name, call, h, k] =>
      return .invoke (← site s) (← name.getStr?) (← invocation call) (← hint h) (← code n k)
    | "subproof", [s, d, proof, k] =>
      return .subproof (← site s) (← law d) (← code n proof) (← code n k)
    | "local", [s, d, proof, k] =>
      return .localLaw (← site s) (← law d) (← code n proof) (← code n k)
    | "eliminate", [s, mode, arms] =>
      let parseArm := fun j => do
        let l :: fields :: body :: more ← arr j | throw "protocol: invalid arm"
        let name ← match more with
          | [] => pure ""
          | [id] => do
            let id ← id.getStr?
            if id.isEmpty then throw "protocol: empty case binder"
            pure id
          | _ => throw "protocol: invalid arm"
        pure (← l.getStr?, ← fields.getNat?, name, ← code n body)
      return .eliminate (← site s) (← split mode) (← many parseArm arms)
    | "calc", [s, lines] =>
      let parseLine := fun j => do
        let [line, p, h] ← arr j | throw "protocol: invalid calculation"
        pure (← site line, ← decodeTerm p, ← hint h)
      return .calc (← site s) (← many parseLine lines)
    | _, _ => throw s!"protocol: malformed instruction {op}"

def program (j : Json) : Except String Program := do
  let [s, d, b] ← arr j | throw "protocol: expected program"
  return ⟨← site s, ← law d, ← code 2048 b⟩

def bookWithDefinitions (hasDefinitions : Bool) (j : Json) : Except String Book := do
  fields j ["format", "module", "exports", "programs"]
  unless (← j.getObjVal? "format") == .str "alaya/proof/1" do throw "protocol: wrong proof version"
  let name ← (← j.getObjVal? "module").getStr?
  let exports ← many Json.getStr? (← j.getObjVal? "exports")
  let programs ← many program (← j.getObjVal? "programs")
  let ids := programs.map (·.law.id)
  if name.isEmpty || (!hasDefinitions && ids.isEmpty) || !ids.Nodup || !exports.Nodup then throw "link: invalid module"
  for id in ids do
    unless id.startsWith (name ++ "::") && !id.contains '/' do throw s!"link: invalid ID {id}"
  for e in exports do
    unless ids.contains e do throw s!"link: missing export {e}"
  return ⟨name, exports, programs⟩

def book := bookWithDefinitions false

def answers (j : Json) : Except String (List Answer) := do
  fields j ["format", "answers"]
  unless (← j.getObjVal? "format") == .str "alaya/evidence/1" do throw "protocol: wrong evidence version"
  many (fun a => do
    let (id, cert) ← named (fun c => (Protocol.decodeCertificate c).mapError (·.message)) a
    return ⟨id, cert⟩) (← j.getObjVal? "answers")

def job (o : Obligation) : Json := Json.mkObj [
  ("claim", Protocol.encodeClaim o.claim), ("role", o.role), ("solver", o.solver),
  ("site", toJson [o.site.line, o.site.column]), ("facts", toJson o.facts)]

def basis (b : Basis) : Json :=
  let ctor := fun c : Constructor => Json.mkObj [("id", c.id), ("label", c.label),
    ("fields", toJson c.fields), ("recursive", toJson c.recursive)]
  let family := fun t : Family => Json.mkObj [("id", t.id), ("principle", t.principle),
    ("cases", .arr (t.cases.map ctor).toArray)]
  let cover := fun c : Cover => Json.mkObj [("id", c.id), ("premises", toJson c.premises),
    ("cases", .arr (c.cases.map fun (n, k) => Json.arr #[toJson n, toJson k]).toArray)]
  Json.mkObj [("interpretation", b.interpretation), ("catalog", Protocol.catalog b.env), ("families", .arr (b.families.map family).toArray),
    ("covers", .arr (b.covers.map cover).toArray),
    -- Methods elaborate to ordinary fully qualified applications. This table
    -- is a view for authors. The reviewer checks the actual rule and policy.
    ("composition", .arr (b.composition.map fun j => Json.mkObj [
      ("left", j.left), ("right", j.right), ("result", j.result), ("rule", j.rule)]).toArray)]

end Codec
end Alaya.Language
