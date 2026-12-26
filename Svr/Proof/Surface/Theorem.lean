import Svr.Proof.Completeness

/-! A canonical, standalone Rust theorem file. The verifier receives the
public declaration separately, checks its spelling, reads a scoped proof
expression from the file, and plans the resulting program without a solver. -/
namespace Svr.Proofs.Rust
open Alaya Alaya.Proof Alaya.Evidence Svr.Evidence.Surface

private def reserved : List String := [
  "as","break","const","continue","crate","else","enum","extern","false","fn","for","if",
  "impl","in","let","loop","match","mod","move","mut","pub","ref","return","self","Self",
  "static","struct","super","trait","true","type","unsafe","use","where","while","async",
  "await","dyn","abstract","become","box","do","final","macro","override","priv","typeof",
  "unsized","virtual","yield","try","gen","_"]

def identifier (s : String) : Bool :=
  match s.toList with
  | [] => false
  | ch::cs => (ch.isAlpha || ch == '_') && !reserved.contains s &&
    cs.all fun c => c.isAlpha || c.isDigit || c == '_'

/-- This printer is deliberately for flat public modules. The restrictions
only concern the extra Rust rendering, not program completeness in Lean. -/
def representable (c : Specification) : Bool :=
  let d := c.law
  let args := d.args.map Prod.fst
  let facts := (d.requires.map Prod.fst).filter (!·.isEmpty)
  match d.id.splitOn "::" with
  | [m,f] =>
    identifier m && identifier f && d.decreases.isNone &&
    decide args.Nodup && decide facts.Nodup && facts.all identifier &&
    args.all fun x => identifier x && x != "result" &&
      !(x.startsWith "v" && (x.drop 1).toString.toNat?.isSome)
  | _ => false

private def showType (ty : RawTy) : String := (render (printTy ty)).trimAscii.toString

/-- Substitute the declaration's *value* names in the printed header.
Variables introduced by logic lambdas use a separate vN namespace.
Symbols are individually quoted and are never interpreted as variables. -/
private def formula (names : List String) (p : Raw) : String :=
  let renderOne (tok : Token) :=
    match tok.index? 'x' with
    | some i => names[i]?.getD ("x" ++ i.repr) ++ " "
    | none => render [tok]
  (String.join ((term {} 0 p).map renderOne)).trimAscii.toString

def header (c : Specification) : String :=
  let d := c.law
  let seg := d.id.splitOn "::"
  let args := d.args.map fun (x,t) => x ++ ": " ++ showType t
  let ts := (List.range d.params).map fun i => "T" ++ i.repr
  let types := if ts.isEmpty then "" else "<" ++ String.intercalate ", " ts ++ ">"
  let names := (d.args.map Prod.fst).reverse
  let pre := d.requires.map fun (n,p) =>
    "  #[requires(" ++ (if n.isEmpty then "" else n ++ ", ") ++ formula names p ++ ")]\n"
  let post := formula (if d.result.isSome then "result" :: names else names) d.ensures
  let result := d.result.map (fun t => " -> " ++ showType t) |>.getD ""
  let rules := c.allowed.map fun id => (render [.literal id]).trimAscii.toString
  "#[svr_proof::module]\npub mod " ++ seg[0]?.getD "" ++ " {\n  #[theorem]\n" ++
  "  #[using(" ++ String.intercalate ", " rules ++ ")]\n" ++
  String.join pre ++ "  #[ensures(" ++ post ++ ")]\n" ++
  "  pub fn " ++ seg[1]?.getD "" ++ types ++ "(" ++ String.intercalate ", " args ++ ")" ++
  result ++ " {\n    by_contract!({\n        "

def sites (c : Specification) : Specification.Locations :=
  ⟨⟨6 + c.law.requires.length,7⟩,⟨7 + c.law.requires.length,5⟩⟩

def source (c : Specification) (d : Proof.Certificate) : String :=
  header c ++ render (printBody d ++ [key "}", key "}"])

/-- Parse relative to a separately supplied declaration. Compare the
entire header, including local names, result type and permissions. -/
def read (c : Specification) (text : String) : Option Expression := do
  let tail := String.ofList (text.toList.drop (header c).length)
  unless text = header c ++ tail do none
  let (e,rest) ← (bounded (readBody empty true)).run (← tokenize tail)
  unless rest = [key "}", key "}"] do none
  return e

theorem read_source (c : Specification) (d : Proof.Certificate) :
    read c (source c d) = some (quoteProof d) := by
  have trim (a b : String) : String.ofList ((a ++ b).toList.drop a.length) = b := by
    rw [String.toList_append, ← String.length_toList, List.drop_left, String.ofList_toList]
  simp only [read, source, trim, ↓reduceIte, tokenize_render, option_ok, read_printBody]
  rfl

def parseAs (c : Specification) (text : String) : Except String Program := do
  unless representable c do throw "source: invalid Rust declaration names"
  let some e := read c text | throw "source: expected the fixed header and a proof body"
  let d ← elaborate e
  unless source c d = text do throw "source: noncanonical theorem spelling"
  return c.program (sites c) e

theorem parse_source {c : Specification} {d : Proof.Certificate}
    (named : representable c = true) (ok : elaborate (quoteProof d) = .ok d) :
    parseAs c (source c d) = .ok (c.program (sites c) (quoteProof d)) := by
  simp only [parseAs, named, read_source, ok, Bind.bind, Except.bind, ↓reduceIte]
  rfl

theorem faithful {c : Specification} {text : String} {p : Program}
    (parsed : parseAs c text = .ok p) :
    p.law = c.law ∧ ∃ d, text = source c d ∧ p = c.program (sites c) (quoteProof d) := by
  unfold parseAs at parsed
  cases named : representable c with
  | false => simp [named] at parsed; contradiction
  | true =>
    simp only [named, ↓reduceIte] at parsed
    cases reader : read c text with
    | none => rw [reader] at parsed; contradiction
    | some e =>
      rw [reader] at parsed
      cases ok : elaborate e with
      | error msg => simp only [ok, Bind.bind, Except.bind] at parsed; contradiction
      | ok d =>
        by_cases same : source c d = text
        · subst text
          rw [read_source] at reader
          cases reader
          simp only [ok, Bind.bind, Except.bind, ↓reduceIte] at parsed
          cases parsed
          exact ⟨rfl,d,rfl,rfl⟩
        · simp only [ok, Bind.bind, Except.bind, same, ↓reduceIte] at parsed
          cases parsed

def verify (i : Input) (c : Specification) (text : String) (out : Lean.Name) :=
  (parseAs c text).bind fun p => review i p none out

/-- Actual text in, actual planner and replay action out. The file can
contribute neither a new postcondition nor any additional permissions. -/
theorem complete {i : Input} {c : Specification} {d : Proof.Certificate}
    (named : representable c = true) (wf : c.WellFormed i) (ok : c.Compiled i d) :
    ∃ text p e, parseAs c text = .ok p ∧ c.Realizes i d (sites c) p e ∧
      ∀ out, verify i c text out =
        .ok (.direct (c.root i (sites c) e) none, c.replay i (sites c) e d out) := by
  have okProgram := Specification.construct (sites c) wf ok
  have parsed := parse_source named okProgram.exact_proof
  refine ⟨_, _, _, parsed, okProgram, ?_⟩
  intro out
  rw [verify, parsed]
  exact okProgram.checker out

run_meta Svr.audit [``read_source, ``parse_source, ``faithful, ``complete]
#print axioms faithful
#print axioms complete

deriving instance DecidableEq for Law, Hint

/-- Check the *actual* Rust lowering, including both sites and the whole
expression. No theorem is created by the comparison. -/
def compareLowering (c : Specification) (decoded : Except String Program) (book : Book) :
    Except String Program := do
  let p ← decoded
  let [q] := book.programs | throw "source: expected one public theorem"
  unless book.exports = [c.law.id] ∧ (c.law.id.splitOn "::").head? = some book.moduleId do
    throw "source: wrong module or exports"
  let .contract s h := p.code | throw "source: expected a proof"
  let .contract t k := q.code | throw "source: different proof program"
  unless p.site = q.site ∧ p.law = q.law ∧ s = t ∧ h = k do
    throw "source: Rust lowering differs from the fixed theorem"
  return q

theorem compared {c : Specification} {decoded : Except String Program} {book : Book} {q : Program}
    (h : compareLowering c decoded book = .ok q) :
    book.programs = [q] ∧ decoded = .ok q := by
  unfold compareLowering at h
  cases parsed : decoded with
  | error msg => simp only [parsed, Bind.bind, Except.bind] at h; cases h
  | ok p =>
    simp only [parsed, Bind.bind, Except.bind] at h
    split at h
    · rename_i candidate one
      split at h
      · split at h
        · rename_i s hint left
          split at h
          · rename_i t other right
            split at h
            · rename_i same
              obtain ⟨a,b,rfl,rfl⟩ := same
              have equal : p = candidate := by
                cases p
                cases candidate
                simp_all only
              cases h
              exact ⟨one,congrArg Except.ok equal⟩
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h

def reconcile (c : Specification) (text : String) (book : Book) : Except String Program :=
  compareLowering c (parseAs c text) book

theorem reconciled {c : Specification} {text : String} {book : Book} {q : Program}
    (h : reconcile c text book = .ok q) :
    book.programs = [q] ∧ parseAs c text = .ok q := compared h

run_meta Svr.audit [``compared, ``reconciled]

def single (c : Specification) (p : Program) : Book :=
  ⟨(c.law.id.splitOn "::").head?.getD "", [c.law.id], [p]⟩

theorem compare_single {c : Specification} (named : representable c = true)
    (loc : Specification.Locations) (e : Expression) :
    let p := c.program loc e
    compareLowering c (.ok p) (single c p) = .ok p := by
  have head : ∃ m, (c.law.id.splitOn "::").head? = some m := by
    dsimp only [representable] at named
    split at named
    · rename_i name id eq
      exact ⟨name,by rw [eq]; rfl⟩
    · contradiction
  obtain ⟨m,hm⟩ := head
  simp only [compareLowering, single, Bind.bind, Except.bind,
    Specification.program, hm, Option.getD_some, and_self, ↓reduceIte]
  rfl

theorem roundtrip {c : Specification} {d : Proof.Certificate}
    (named : representable c = true) (ok : elaborate (quoteProof d) = .ok d) :
    let p := c.program (sites c) (quoteProof d)
    reconcile c (source c d) (single c p) = .ok p := by
  simp only [reconcile, parse_source named ok]
  exact compare_single named _ _

/-- A checked lowering cannot redirect the checker to a different
program, even if it supplies another valid proof of the same theorem. -/
theorem same_review {c : Specification} {text : String} {book : Book} {q : Program}
    (ok : reconcile c text book = .ok q) (i : Input) (out : Lean.Name) :
    review i q none out = verify i c text out := by
  rw [verify, (reconciled ok).2]
  rfl

run_meta Svr.audit [``roundtrip, ``same_review]

end Svr.Proofs.Rust
