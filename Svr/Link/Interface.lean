import Alaya.Language.Module

/-! A public header names a fixed interpretation, logical declarations,
runtime contracts, additional theorems, and available search strategies.
The header has no native theorem names. Those come only from replay. -/
namespace Svr.Link
open Alaya Alaya.Proof Alaya.Language Lean

structure Interface where
  moduleId : String
  profile : String
  definitions : List SpecFn
  contracts : List Law
  theorems : List Law
  strategies : List String

namespace Interface

def laws (h : Interface) := h.contracts ++ h.theorems

def parse (j : Json) : Except String Interface := do
  Codec.fields j ["format", "module", "profile", "definitions", "contracts", "theorems", "strategies"]
  unless (← j.getObjVal? "format") == .str "alaya/interface/1" do throw "link: interface version"
  return {
    moduleId := ← (← j.getObjVal? "module").getStr?
    profile := ← (← j.getObjVal? "profile").getStr?
    definitions := ← Codec.many Protocol.decodeDefinition (← j.getObjVal? "definitions")
    contracts := ← Codec.many Codec.law (← j.getObjVal? "contracts")
    theorems := ← Codec.many Codec.law (← j.getObjVal? "theorems")
    strategies := ← Codec.many Json.getStr? (← j.getObjVal? "strategies") }

def decode (text : String) := (Json.parse text).bind parse

/-- Check declarations in dependency order in the current interpretation.
The native proof of each rule will still have to match this interpretation. -/
def validate (h : Interface) (basis : Basis) : Except String Unit := do
  let ids := h.definitions.map SpecFn.id ++ h.laws.map Law.id ++ h.strategies
  unless ids.Nodup do throw "link: duplicate public ID"
  for id in h.laws.map Law.id ++ h.strategies do
    unless id.startsWith (h.moduleId ++ "::") do throw s!"link: foreign ID {id}"
  for f in h.definitions do
    unless f.id.startsWith (h.moduleId ++ ".") do throw s!"link: foreign definition {f.id}"
  let probe : Claim := {name := h.moduleId, definitions := h.definitions, target := .const "True"}
  let .ok registry := basis.env.registry probe | throw "link: ill-typed declarations or cyclic imports"
  for law in h.laws do
    if basis.env.rules.any (·.id == law.id) then throw s!"link: conflicting {law.id}"
    if let .error e := registry.resolver.checkAs law.params [] law.statement .prop then
      throw s!"link: invalid signature {law.id} / {Wire.diagnostic e}"

def matchesBook (h : Interface) (book : Book) : Except String Unit := do
  unless book.moduleId == h.moduleId && (book.exports.mergeSort == (h.laws.map Law.id).mergeSort) do
    throw "link: incompatible public names"
  for law in h.laws do
    let [p] := book.programs.filter (·.law.id == law.id) | throw s!"link: missing {law.id}"
    unless law == p.law do throw s!"link: incompatible declaration {law.id}"

/-- Clients get exactly the declared public names. Every name is bound
to a verifier-owned theorem in an already checked module. -/
def client (h : Interface) (basis : Basis) (source : Name) : Input :=
  let init : Input := {basis, definitions := h.definitions, external := h.laws.map Law.id}
  h.laws.foldl (fun i d =>
    let out := source ++ Name.mkSimple ((d.id.splitOn "::").getLast?.getD d.id)
    i.extend d ⟨d.id, d.params, d.statement, out⟩) init

/-- Independently audit imported proofs, including public names not used by
this client. Every candidate must prove the current exact statement. -/
def checkImports (h : Interface) (basis : Basis) (source : Name)
    (out : Name := source) : MetaM Unit := do
  let i := h.client basis source
  for law in h.laws do
    let claim : Claim := {
      name := law.id, params := law.params, target := law.statement,
      definitions := h.definitions, allowed := [law.id] }
    let cert : Proof.Certificate := {
      steps := #[⟨0, .fact law.id ((List.range law.params).map RawTy.param)⟩], conclusion := 0 }
    let n := out ++ Name.mkSimple ((law.id.splitOn "::").getLast?.getD law.id)
    let _ ← install i.basis.env claim cert law.id (n ++ `importChecked)

end Interface

end Svr.Link
