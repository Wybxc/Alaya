import Alaya.Language.Surface.Body
import Alaya.Language.Evidence.Answers

/-! A canonical Rust source format for deterministic, fully explicit
evidence. The only inputs to the reader are characters from the source
file. It returns proof expressions, without access to claims, signatures,
search results or saved derivations. -/
namespace Alaya.Evidence.Surface
open Alaya Alaya.Proof Alaya.Evidence Alaya.Language

def entries : List Answer → Tokens
  | [] => [key "}"]
  | a :: xs => [key "proof!(", .literal a.path, key ",", key "{"] ++
      printBody a.evidence ++ entries xs

def readEntries : Nat → Reader Answers.Named
  | 0 => failure
  | n+1 => do
    match ← word with
    | "}" => return []
    | "proof!(" =>
      let path ← literal
      expect (key ",")
      expect (key "{")
      let e ← bounded (readBody empty true)
      let rest ← readEntries n
      return (path,e) :: rest
    | _ => failure

private theorem entries_read (xs : List Answer) (ts : Tokens) {n : Nat}
    (len : (entries xs).length ≤ n) :
    (readEntries n).run (entries xs ++ ts) = some (Answers.quoteAll xs,ts) := by
  induction xs generalizing n with
  | nil =>
    cases n with
    | zero => simp [entries] at len
    | succ => rfl
  | cons a xs ih =>
    cases n with
    | zero => simp [entries] at len
    | succ n =>
      have bound : (entries xs).length ≤ n := by
        simp only [entries, List.length_append, List.length_cons] at len
        omega
      simp only [entries, List.append_assoc, List.cons_append, List.nil_append, readEntries,
        StateT.run_bind, read_word, option_ok, read_literal, read_expect, read_printBody, ih bound,
        read_return]
      rfl

def tokens (xs : List Answer) :=
  [key "#[alaya::module]", key "pub", key "mod", key "quoted{"] ++ entries xs

def readModule : Reader Answers.Named := do
  expect (key "#[alaya::module]")
  expect (key "pub")
  expect (key "mod")
  expect (key "quoted{")
  bounded readEntries

def source (xs : List Answer) := render (tokens xs)

def parseSource (text : String) : Option Answers.Named := do
  let (terms,[]) ← readModule.run (← tokenize text) | none
  return terms

theorem parse_source (xs : List Answer) :
    parseSource (source xs) = some (Answers.quoteAll xs) := by
  have body : (bounded readEntries).run (entries xs) = some (Answers.quoteAll xs,[]) := by
    change (readEntries (entries xs).length).run (entries xs) = _
    simpa using entries_read xs [] (Nat.le_refl _)
  simp only [source, parseSource, tokenize_render, option_ok, tokens, List.cons_append,
    List.nil_append, readModule, StateT.run_bind, read_expect, body]
  rfl

/-- A single compiled derivation has a concrete writable expression.
This theorem uses the canonical reader, not syn or a hypothetical parser. -/
theorem relative_complete {s : Signature} {r : Resolver s} {tr : Translation} {claim : Claim}
    {rules : Std.TreeMap Alaya.Id (Rule × Lean.Expr)} {d : Proof.Certificate} {value}
    (ok : Alaya.Proof.compile r tr claim rules d = .ok value) :
    ∃ text e, parseSource text = some [(claim.name,e)] ∧ e.HoleFree ∧ elaborate e = .ok d ∧
      ∀ env name, (elaborate e).map (fun c => validate env claim c name) =
        .ok (validate env claim d name) := by
  exact ⟨source [⟨claim.name,d⟩], quoteProof d, parse_source [⟨claim.name,d⟩], compiled_complete ok⟩

/-- Reject alternate spellings (for example p01 for p1) in this
narrow format. The ordinary author parser accepts free formatting and
uses lexical identifiers. It has a separate entry point. -/
def recover (text : String) : Except String (Answers.Named × List Answer) := do
  let some es := parseSource text | throw "evidence: expected canonical Rust proof source"
  let xs ← Answers.close es
  unless source xs = text do throw "evidence: noncanonical Rust proof spelling"
  return (es,xs)

theorem recover_source (xs : List Answer) (ok : ∀ a ∈ xs, Answers.Compiled a.evidence) :
    recover (source xs) = .ok (Answers.quoteAll xs,xs) := by
  simp only [recover, parse_source, Answers.quote_close xs ok, Bind.bind, Except.bind, ↓reduceIte]
  rfl

theorem canonical {text : String} {es : Answers.Named} {xs : List Answer}
    (ok : recover text = .ok (es,xs)) : source xs = text ∧ parseSource text = some es ∧
      Answers.close es = .ok xs := by
  unfold recover at ok
  cases read : parseSource text with
  | none => rw [read] at ok; contradiction
  | some terms =>
    rw [read] at ok
    cases closed : Answers.close terms with
    | error msg =>
      simp only [closed, Bind.bind, Except.bind] at ok
      contradiction
    | ok answers =>
      by_cases eq : source answers = text
      · simp only [closed, Bind.bind, Except.bind, eq, ↓reduceIte] at ok
        cases ok
        exact ⟨eq, rfl, closed⟩
      · simp only [closed, Bind.bind, Except.bind, eq, ↓reduceIte] at ok
        contradiction

def replay (i : Input) (book : Book) (text : String) (name : Lean.Name) :
    Except String (Lean.MetaM CheckedModule) :=
  (recover text).map (fun input => checkBook i book input.2 name)

theorem same_checker (i : Input) (book : Book) (xs : List Answer) (name : Lean.Name)
    (ok : ∀ a ∈ xs, Answers.Compiled a.evidence) :
    replay i book (source xs) name = .ok (checkBook i book xs name) := by
  rw [replay, recover_source xs ok]
  rfl

def checkSource (i : Input) (ir text : String) (name : Lean.Name) :
    Lean.MetaM CheckedModule := do
  let book ← readBook ir
  match replay i book text name with
  | .error msg => throwError "{msg}"
  | .ok act => act

run_meta Alaya.Language.audit [``parse_source, ``relative_complete, ``recover_source, ``canonical, ``same_checker]
#print axioms relative_complete
#print axioms same_checker

end Alaya.Evidence.Surface
