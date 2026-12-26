import Lean.Data.Json
import Alaya.Typing.Error

/-! Versioned, language-independent transport. A document contains a type
parameter count and a term. Only the caller selects the declaration environment. -/
namespace Alaya.Wire
open Lean

def version := "alaya/1"
private def tuple (xs : List Json) := Json.arr xs.toArray

mutual
def encodeTy : RawTy → Json
  | .prop => tuple ["prop"]
  | .param i => tuple ["param", toJson i]
  | .arr a b => tuple ["arr", encodeTy a, encodeTy b]
  | .ctor id args => tuple ["con", id, tuple (encodeArgs args)]
def encodeArgs : RawArgs → List Json
  | .nil => []
  | .cons a as => encodeTy a :: encodeArgs as
end

def encodeTerm : Raw → Json
  | .var i => tuple ["var", toJson i]
  | .const id args => tuple ["const", id, tuple (args.map encodeTy)]
  | .app f x => tuple ["app", encodeTerm f, encodeTerm x]
  | .lam dom body => tuple ["lam", encodeTy dom, encodeTerm body]

def encode (n : Nat) (e : Raw) : String := (tuple [version, toJson n, encodeTerm e]).compress

private def readTy : Nat → Json → Except String RawTy
  | 0, _ => .error "type depth limit"
  | k+1, j => do
    match (← j.getArr?).toList with
    | [.str "prop"] => return .prop
    | [.str "param", i] => return .param (← i.getNat?)
    | [.str "arr", a, b] => return .arr (← readTy k a) (← readTy k b)
    | [.str "con", .str id, ts] =>
      return .con id (← (← ts.getArr?).toList.mapM (readTy k))
    | _ => throw "invalid type tag or field count"

private def readRaw : Nat → Json → Except String Raw
  | 0, _ => .error "term depth limit"
  | k+1, j => do
    match (← j.getArr?).toList with
    | [.str "var", i] => return .var (← i.getNat?)
    | [.str "const", .str id, args] =>
      return .const id (← (← args.getArr?).toList.mapM (readTy 256))
    | [.str "app", f, x] => return .app (← readRaw k f) (← readRaw k x)
    | [.str "lam", dom, body] => return .lam (← readTy 256 dom) (← readRaw k body)
    | _ => throw "invalid term tag or field count"

def decodeTy (input : Json) : Except String RawTy := readTy 256 input
def decodeTerm (input : Json) : Except String Raw := readRaw 512 input

def decode (input : String) : Except String (Nat × Raw) := do
  let doc ← Json.parse input
  let [.str v, params, body] := (← doc.getArr?).toList | throw "expected [version, params, term]"
  unless v == version do throw s!"unsupported IR version {v}"
  return (← params.getNat?, ← readRaw 512 body)

mutual
def formatTy : RawTy → String
  | .param i => s!"α{i}"
  | .prop => "Prop"
  | .arr a b => s!"({formatTy a} → {formatTy b})"
  | .ctor id .nil => id
  | .ctor id args => id ++ " " ++ String.intercalate " " (formatArgs args)
def formatArgs : RawArgs → List String
  | .nil => []
  | .cons a as => formatTy a :: formatArgs as
end

def diagnostic : Error → String
  | .unbound i => s!"scope: unbound variable #{i}"
  | .typeParam i n => s!"scope: type parameter {i} outside {n} parameters"
  | .unknownType id => s!"lookup: unknown type {id}"
  | .unknownFact id => s!"proof: unknown fact {id}"
  | .unknownConst id => s!"lookup: unknown constant {id}"
  | .arity id k m => s!"arity: {id} expects {k} arguments, got {m}"
  | .notFunction ty => s!"application: {formatTy ty} is not a function"
  | .mismatch a b => s!"type: expected {formatTy a}, got {formatTy b}"
  | .conflict id => s!"link: conflicting ID {id}"
  | .badNative id => s!"link: native binding mismatch for {id}"
  | .opaqueDefinition id => s!"unfold: {id} requires explicit unfolding"
  | .expectedCall id => s!"unfold: expected a call to {id}"
  | .targetMismatch => "proof: target mismatch"
  | .roundTrip => "internal: erasure differs from source"

end Alaya.Wire
