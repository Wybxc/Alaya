import Svr.Proof.Quotation
import Alaya.Protocol.Proof

namespace Svr.Evidence.Codec
open Lean Alaya Alaya.Proof
open Alaya.Wire (encodeTerm encodeTy decodeTerm decodeTy)

private def tuple (xs : List Json) := Json.arr xs.toArray
private def items (x : Json) := x.getArr?.map Array.toList
private def only (j : Json) (keys : List String) : Except String Unit := do
  let obj ← j.getObj?
  unless obj.size == keys.length && keys.all (fun k => obj.contains k) do
    throw "evidence: wrong fields"

private def entry (tag : String) (arg : Json) := Json.mkObj [(tag, arg)]
private def encodeHead : Head → Json
  | .premise i => entry "premise" (toJson i)
  | .localFact name => entry "local_fact" name
  | .rule id ts => entry "rule" (tuple [id, tuple (ts.map encodeTy)])
  | .lift => "lift"
  | .introduce => "introduce"
  | .specialize xs => entry "specialize" (tuple (xs.map encodeTerm))
  | .modusPonens => "modus_ponens"
  | .both => "both"
  | .left => "left"
  | .right => "right"
  | .witness p x => entry "witness" (tuple [encodeTerm p, encodeTerm x])
  | .eliminate p => entry "eliminate" (encodeTerm p)
  | .refl t => entry "refl" (encodeTerm t)
  | .symm => "symm"
  | .trans => "trans"
  | .congr => "congr"
  | .funext => "funext"
  | .rewrite dir path x y =>
    entry "rewrite" (tuple [if dir == .forward then "forward" else "backward",
      tuple (path.map fun e => if e == .fn then "fn" else "arg"), encodeTerm x, encodeTerm y])
  | .transport => "transport"
  | .change p fuel => entry "change" (tuple [encodeTerm p, toJson fuel])
  | .normalize fuel => entry "normalize" (toJson fuel)
  | .unfold id p => entry "unfold" (tuple [id, encodeTerm p])
  | .hole p => entry "hole" (p.map encodeTerm |>.getD .null)

private def encodeBinder (b : Binder) : Json :=
  let kind := match b.parameter with
    | .arbitrary ty => entry "arbitrary" (encodeTy ty)
    | .assume p => entry "assume" (encodeTerm p)
  tuple [b.name, toJson b.within, kind]

private def encodeLet (b : Binding) : Json :=
  tuple [b.name, toJson b.within, encodeHead b.head, toJson b.args]

def encode (e : Expression) : Json := Json.mkObj [
  ("binders", tuple (e.binders.map encodeBinder)), ("lets", tuple (e.lets.map encodeLet)),
  ("result", e.result)]

private def optional (read : Json → Except String α) : Json → Except String (Option α)
  | .null => pure none
  | j => some <$> read j

private def single (j : Json) : Except String (String × Json) := do
  let [pair] := (← j.getObj?).toList | throw "evidence: expected a single operator"
  return pair

private def edge : Json → Except String Edge
  | .str "fn" => .ok .fn
  | .str "arg" => .ok .arg
  | _ => .error "evidence: unknown rewrite path edge"

private def dir : Json → Except String Direction
  | .str "forward" => .ok .forward
  | .str "backward" => .ok .backward
  | _ => .error "evidence: unknown direction"

private def decodeHead : Json → Except String Head
  | .str "lift" => .ok .lift
  | .str "introduce" => .ok .introduce
  | .str "modus_ponens" => .ok .modusPonens
  | .str "both" => .ok .both
  | .str "left" => .ok .left
  | .str "right" => .ok .right
  | .str "symm" => .ok .symm
  | .str "trans" => .ok .trans
  | .str "congr" => .ok .congr
  | .str "funext" => .ok .funext
  | .str "transport" => .ok .transport
  | j => do
    match ← single j with
    | ("premise", i) => return .premise (← i.getNat?)
    | ("local_fact", .str x) => return .localFact x
    | ("specialize", xs) => return .specialize (← (← items xs).mapM decodeTerm)
    | ("eliminate", p) => return .eliminate (← decodeTerm p)
    | ("refl", x) => return .refl (← decodeTerm x)
    | ("normalize", n) => return .normalize (← n.getNat?)
    | ("hole", x) => return .hole (← optional decodeTerm x)
    | (op, xs) =>
      match op, ← items xs with
      | "rule", [.str id, ts] => return .rule id (← (← items ts).mapM decodeTy)
      | "witness", [p,x] => return .witness (← decodeTerm p) (← decodeTerm x)
      | "change", [p,n] => return .change (← decodeTerm p) (← n.getNat?)
      | "unfold", [.str id, p] => return .unfold id (← decodeTerm p)
      | "rewrite", [d,path,x,y] =>
        return .rewrite (← dir d) (← (← items path).mapM edge) (← decodeTerm x) (← decodeTerm y)
      | _, _ => throw s!"evidence: unknown head or wrong arity {op}"

private def decodeBinder (j : Json) : Except String Binder := do
  let [.str name, within, op] ← items j | throw "evidence: malformed binder"
  let param ← match ← single op with
    | ("arbitrary", ty) => pure (Parameter.arbitrary (← decodeTy ty))
    | ("assume", p) => pure (Parameter.assume (← decodeTerm p))
    | _ => throw "evidence: expected assumption or variable"
  return ⟨name, ← optional Json.getStr? within, param⟩

private def decodeLet (j : Json) : Except String Binding := do
  let [.str name, within, op, args] ← items j | throw "evidence: malformed binding"
  return ⟨name, ← optional Json.getStr? within, ← decodeHead op, ← (← items args).mapM Json.getStr?⟩

def decode (j : Json) : Except String Expression := do
  only j ["binders", "lets", "result"]
  return ⟨← (← items (← j.getObjVal? "binders")).mapM decodeBinder,
    ← (← items (← j.getObjVal? "lets")).mapM decodeLet, ← (← j.getObjVal? "result").getStr?⟩

def expressions (items : List (String × Expression)) : Json := Json.mkObj [
  ("format", "svr/expressions/1"),
  ("expressions", tuple (items.map fun (name,e) => tuple [name, encode e]))]

/-- This mode cannot invoke automation. The resulting proposal still
needs ordinary independent validation against the original program. -/
def close (j : Json) : Except String Json := do
  only j ["format", "expressions"]
  unless (← j.getObjVal? "format") == .str "svr/expressions/1" do throw "wrong expression version"
  let answers ← (← items (← j.getObjVal? "expressions")).mapM fun pair => do
    let [.str name, data] ← items pair | throw "evidence: expected name and proof"
    let e ← decode data
    let cert ← (elaborate e).mapError fun msg => s!"{name}: {msg}"
    return tuple [name, Protocol.encodeCertificate cert]
  return Json.mkObj [("format", "svr/evidence/1"), ("answers", tuple answers)]

end Svr.Evidence.Codec
