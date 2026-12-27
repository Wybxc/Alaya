import Alaya.Language.Surface.Function.Fields
import Alaya.Language.Surface.Reconcile

/-! An independently readable explicit signature. Neither the input law
nor the authorized rules are parameters to readHeader. Comparing both
with the fixed external specification is a separate check. -/
namespace Alaya.Language.Rust.FunctionSource
open Alaya Alaya.Evidence Alaya.Evidence.Surface

def moduleName (c : Specification) := (c.law.id.splitOn "::")[0]?.getD ""
def functionName (c : Specification) := (c.law.id.splitOn "::")[1]?.getD ""

def acceptsNames (xs : List (String × RawTy)) : Bool :=
  decide (names xs).Nodup && (names xs).all ordinary

/-- This source form covers flat public declarations with explicit,
distinct identifiers. All mathematical binders exist before the first
proof parameter. The result binder stays inside its predicate. -/
def representable (c : Specification) : Bool :=
  let d := c.law
  let ns := d.args.map Prod.fst ++ d.requires.map Prod.fst
  let extra := match d.result with
    | none => true
    | some t => !ns.contains "result" && acceptsNames (d.args ++ [("result",t)])
  Rust.representable c && decide (d.id = moduleName c ++ "::" ++ functionName c) &&
    d.decreases.isNone && decide ns.Nodup && ns.all identifier && acceptsNames d.args && extra

def header (c : Specification) : Tokens :=
  let d := c.law
  [key "#[alaya::module]", key "pub", key "mod", spelling (moduleName c),
    key "{", key "#[using("] ++ c.allowed.flatMap permission ++
  [key ")]", key "pub", key "fn", spelling (functionName c)] ++ generics d.params ++
  fields d.args (varsFor d.args) d.requires ++ post d.args d.result d.ensures ++
  [key "{", key "by_contract!({"]

def readHeader : Reader (ProofSignature × List String) := do
  expect (key "#[alaya::module]")
  expect (key "pub")
  expect (key "mod")
  let m ← readName
  expect (key "{")
  expect (key "#[using(")
  let allowed ← readRules
  expect (key ")]")
  expect (key "pub")
  expect (key "fn")
  let f ← readName
  let params ← readGenerics
  let xs ← readValues
  let hs ← readProofs (varsFor xs)
  expect (key ")")
  expect (key "->")
  let result ← readPost xs
  expect (key "{")
  expect (key "by_contract!({")
  return (⟨m ++ "::" ++ f,params,xs,hs.map (fun (name,p) => (name,.proves p)),result,none⟩,allowed)

theorem name_parts {c : Specification} (named : representable c = true) :
    Rust.representable c = true ∧ c.law.id = moduleName c ++ "::" ++ functionName c ∧
      c.law.decreases = none := by
  simp only [representable, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at named
  obtain ⟨⟨⟨⟨⟨⟨old,id⟩,pureLaw⟩,_⟩,_⟩,_⟩,_⟩ := named
  exact ⟨old,id,pureLaw⟩

theorem header_ok {c : Specification} (named : representable c = true) (ts : Tokens) :
    readHeader.run (header c ++ ts) = some ((ProofSignature.ofLaw c.law,c.allowed),ts) := by
  obtain ⟨_,id,dec⟩ := name_parts named
  simp only [header, List.append_assoc, List.cons_append, List.nil_append, readHeader,
    StateT.run_bind, read_expect, name_ok, option_ok, rules_ok, generics_ok, values_ok,
    proofs_ok, post_ok, read_return]
  simp only [ProofSignature.ofLaw, ← id, dec]

theorem lower_header {c : Specification} (named : representable c = true) (ts : Tokens) :
    (do
      let ((s,a),rest) ← readHeader.run (header c ++ ts)
      return (s.spec a,rest) : Option (Specification × Tokens)) = some (c,ts) := by
  rw [header_ok named]
  simp [ProofSignature.ofSpecification]

run_meta Alaya.Language.audit [``header_ok, ``lower_header]
#print axioms lower_header
end Alaya.Language.Rust.FunctionSource
