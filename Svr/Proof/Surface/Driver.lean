import Svr.Proof.Surface.Function

/-! The command-line boundary accepts a declaration and permission list
separately. The proof producer supplies only a theorem body. -/
namespace Svr.Proofs.Rust
open Lean Alaya Alaya.Proof

def declaration (text : String) : Except String Specification := do
  let obj ← Json.parse text
  Codec.fields obj ["format","law","allowed"]
  unless (← obj.getObjVal? "format") == .str "svr/specification/1" do
    throw "source: expected svr/specification/1"
  let law ← Codec.law (← obj.getObjVal? "law")
  let allowed ← Codec.many Json.getStr? (← obj.getObjVal? "allowed")
  let c : Specification := ⟨law, allowed⟩
  unless representable c do throw "source: invalid Rust declaration names"
  return c

def writeTheorem (spec evidence : String) : Except String Json := do
  let c ← declaration spec
  let d ← (Protocol.decodeCertificate (← Json.parse evidence)).mapError (·.message)
  return .str (source c d)

def writeFunction (spec evidence : String) : Except String Json := do
  let c ← declaration spec
  unless FunctionSource.representable c do throw "source: unrepresentable proof function"
  let d ← (Protocol.decodeCertificate (← Json.parse evidence)).mapError (·.message)
  return .str (FunctionSource.source c d)

/-- Positive control for the premise, independent of proof-program
construction. This route calls the pinned validator on the original
declaration and certificate. No planner or proof expression is involved. -/
def original (i : Input) (spec evidence : String) (out : Name) : MetaM Json := do
  let request : Except String (Claim × Proof.Certificate) := do
    let c ← declaration spec
    c.check i
    let d ← (Protocol.decodeCertificate (← Json.parse evidence)).mapError (·.message)
    return (c.claim i,d)
  let (q,d) ← match request with
    | .ok ready => pure ready
    | .error msg => throwError "{msg}"
  match ← Alaya.Proof.validate i.basis.env q d out with
  | .error err => throwError "{q.name} / {err.phase}: {err.message}"
  | .ok decl => addDecl decl
  Svr.audit [out]
  let deps ← collectAxioms out
  return Json.mkObj [("ok", true), ("claim", Protocol.encodeClaim q),
    ("axioms", toJson (deps.toList.map Name.toString))]

/-- A replay with a proposed lowering uses that very lowering after
reconciling it. A replay of the source alone needs no Rust process. -/
def checkAs (parse : Specification → String → Except String Program)
    (i : Input) (spec text : String) (lowered : Option String)
    (out : Name) : MetaM Json := do
  let pending : Except String (Plan × MetaM (Rule × List Answer)) := do
    let c ← declaration spec
    let decoded := parse c text
    let p ← match lowered with
      | none => decoded
      | some ir => do
        let book ← Codec.book (← Json.parse ir)
        compareLowering c decoded book
    review i p none out
  let (tree,action) ← match pending with
    | .ok ready => pure ready
    | .error msg => throwError "{msg}"
  let (_,checked) ← action
  let deps ← collectAxioms out
  return Json.mkObj [
    ("ok", true), ("claim", Protocol.encodeClaim tree.claim), ("direct", tree.isDirect),
    ("evidence", Answers.encode checked), ("lowering_checked", lowered.isSome),
    ("axioms", toJson (deps.toList.map Name.toString))]

def checkTheorem := checkAs parseAs
def checkFunction := checkAs FunctionSource.parseAs

end Svr.Proofs.Rust
