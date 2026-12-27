import Alaya.Language.Surface.Function.Header

/-! Reconstruct a full explicit proof function from one standalone
derivation. No requested theorem, permission or proof enters decoding.
Checking requires equality with the external specification. -/
namespace Alaya.Language.Rust.FunctionSource
open Alaya Alaya.Proof Alaya.Evidence Alaya.Evidence.Surface

deriving instance DecidableEq for Specification

def sites : Specification.Locations := ⟨⟨4,9⟩,⟨5,9⟩⟩

def source (c : Specification) (d : Proof.Certificate) : String :=
  render (header c ++ (printBody d ++ [key "}", key "}"]))

def read (text : String) : Option (Specification × Expression) := do
  let ((s,allowed),body) ← readHeader.run (← tokenize text)
  let (e,rest) ← (bounded (readBody empty true)).run body
  unless rest = [key "}", key "}"] do none
  return (s.spec allowed,e)

theorem read_source {c : Specification} (named : representable c = true) (d : Proof.Certificate) :
    read (source c d) = some (c, quoteProof d) := by
  simp only [read, source, tokenize_render, option_ok, header_ok named,
    read_printBody, ↓reduceIte, ProofSignature.ofSpecification]
  rfl

def parseAs (c : Specification) (text : String) : Except String Program := do
  unless representable c do throw "source: unrepresentable proof function"
  let some (actual,e) := read text | throw "source: expected a canonical proof function"
  unless actual = c do throw "source: different declaration or permissions"
  let d ← elaborate e
  unless source actual d = text do throw "source: noncanonical function spelling"
  return actual.program sites e

theorem parse_source {c : Specification} {d : Proof.Certificate}
    (named : representable c = true) (ok : elaborate (quoteProof d) = .ok d) :
    parseAs c (source c d) = .ok (c.program sites (quoteProof d)) := by
  simp only [parseAs, named, read_source named, ok, Bind.bind, Except.bind, ↓reduceIte]
  rfl

/-- Successful reconciliation identifies the law and its ordered permissions,
the exact body including unused steps, and both source sites. -/
theorem faithful {c : Specification} {text : String} {p : Program}
    (parsed : parseAs c text = .ok p) :
    p.law = c.law ∧ ∃ d, read text = some (c,quoteProof d) ∧
      text = source c d ∧ p = c.program sites (quoteProof d) ∧
      elaborate (quoteProof d) = .ok d := by
  unfold parseAs at parsed
  cases named : representable c with
  | false => simp [named] at parsed; contradiction
  | true =>
    simp only [named, ↓reduceIte] at parsed
    cases reader : read text with
    | none => rw [reader] at parsed; contradiction
    | some pair =>
      obtain ⟨other,e⟩ := pair
      rw [reader] at parsed
      by_cases eq : other = c
      · subst other
        simp only [↓reduceIte] at parsed
        cases ok : elaborate e with
        | error msg => simp only [ok, Bind.bind, Except.bind] at parsed; contradiction
        | ok d =>
          by_cases same : source c d = text
          · subst text
            rw [read_source named] at reader
            cases reader
            simp only [ok, Bind.bind, Except.bind, ↓reduceIte] at parsed
            cases parsed
            exact ⟨rfl,d,rfl,rfl,rfl,ok⟩
          · simp only [ok, Bind.bind, Except.bind, same, ↓reduceIte] at parsed
            cases parsed
      · simp only [eq, ↓reduceIte] at parsed; cases parsed

def verify (i : Input) (c : Specification) (text : String) (out : Lean.Name) :=
  (parseAs c text).bind fun p => review i p none out

def reconcile (c : Specification) (text : String) (book : Book) : Except String Program :=
  compareLowering c (parseAs c text) book

theorem roundtrip {c : Specification} {d : Proof.Certificate}
    (named : representable c = true) (ok : elaborate (quoteProof d) = .ok d) :
    let p := c.program sites (quoteProof d)
    reconcile c (source c d) (single c p) = .ok p := by
  simp only [reconcile, parse_source named ok]
  exact compare_single (name_parts named).1 _ _

theorem same_review {c : Specification} {text : String} {book : Book} {q : Program}
    (h : reconcile c text book = .ok q) (i : Input) (out : Lean.Name) :
    book.programs = [q] ∧ review i q none out = verify i c text out := by
  obtain ⟨one,ok⟩ := compared h
  exact ⟨one, by rw [verify, ok]; rfl⟩

theorem relative_complete {s : ProofSignature} {allowed : List String} {i : Input}
    {d : Proof.Certificate} (named : representable (s.spec allowed) = true)
    (wf : (s.spec allowed).WellFormed i) (ok : (s.spec allowed).Compiled i d) :
    let c := s.spec allowed
    let text := source c d
    let e := quoteProof d
    let p := c.program sites e
    read text = some (c,e) ∧ parseAs c text = .ok p ∧
    reconcile c text (single c p) = .ok p ∧
    p.law.statement = s.statement ∧ p.law.result = s.result.output.1 ∧
    c.Realizes i d sites p e ∧ ∀ out, verify i c text out =
      .ok (.direct (c.root i sites e) none, c.replay i sites e d out) := by
  have realized := Specification.construct sites wf ok
  have parsed := parse_source named realized.exact_proof
  refine ⟨read_source named d,parsed,roundtrip named realized.exact_proof,
    s.lower_statement,rfl,realized,?_⟩
  intro out
  rw [verify, parsed]
  exact realized.checker out

run_meta Alaya.Language.audit [``read_source, ``parse_source, ``faithful, ``roundtrip, ``same_review,
  ``relative_complete]
#print axioms faithful
#print axioms relative_complete
end Alaya.Language.Rust.FunctionSource
