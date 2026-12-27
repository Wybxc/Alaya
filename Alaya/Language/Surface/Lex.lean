import Std.Data.String.ToNat
import Alaya.Language.Audit

/-! A small, deterministic reader for the canonical spelling of explicit
Rust proofs. The wider human grammar is handled separately by syn.
Punctuation may share a chunk with a fixed word such as `Eq::trans(`.
Only individual foreign identifiers and obligation names are literals. -/
namespace Alaya.Evidence.Surface

def chunkChar (c : Char) : Bool :=
  !c.isWhitespace && c != '"'

def validChunk (word : String) : Prop :=
  word.toList ≠ [] ∧ ∀ c ∈ word.toList, chunkChar c = true

instance (s : String) : Decidable (validChunk s) := by
  unfold validChunk; infer_instance

inductive Token where
  | word (text : String) (valid : validChunk text)
  | literal (text : String)
  deriving Repr, DecidableEq

abbrev Tokens := List Token

def key (text : String) (h : validChunk text := by decide) := Token.word text h

private theorem digits (n : Nat) : validChunk n.repr := by
  unfold validChunk
  simp only [Nat.toList_repr]
  refine ⟨by exact List.ne_nil_of_length_pos Nat.length_toDigits_pos, ?_⟩
  intro ch mem
  have h := Nat.isDigit_of_mem_toDigits (by decide) (by decide) mem
  simp [chunkChar, Char.isWhitespace]
  repeat' first | constructor | intro same; subst ch; contradiction

def number (n : Nat) := key n.repr (digits n)

def indexed (letter : Char) (n : Nat) (h : chunkChar letter = true := by decide) : Token :=
  key (String.singleton letter ++ n.repr) (by
    simp only [validChunk, String.toList_append, String.toList_singleton, List.singleton_append,
      ne_eq, List.cons_ne_nil, not_false_eq_true, List.forall_mem_cons, true_and]
    exact ⟨h, (digits n).2⟩)

def Token.index? (letter : Char) : Token → Option Nat
  | .literal _ => none
  | .word s _ => do
    let x :: xs := s.toList | none
    if x = letter then (String.ofList xs).toNat? else none

@[simp] theorem index_read (letter : Char) (n : Nat) (h : chunkChar letter = true) :
    (indexed letter n h).index? letter = some n := by
  simp only [indexed, key, Token.index?, String.toList_append, String.toList_singleton,
    List.singleton_append, String.ofList_toList, ↓reduceIte, Nat.toNat?_repr]

private def escape : List Char → List Char
  | [] => ['"']
  | c :: cs =>
    if c = '"' then '\\' :: '"' :: escape cs
    else if c = '\\' then '\\' :: '\\' :: escape cs
    else if c = '\n' then '\\' :: 'n' :: escape cs
    else if c = '\r' then '\\' :: 'r' :: escape cs
    else if c = '\t' then '\\' :: 't' :: escape cs
    else c :: escape cs

private def unescape : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
    if c = '"' then some ([],cs)
    else if c = '\\' then do
      let d :: rest := cs | none
      let ch ← match d with
        | '"' => some '"'
        | '\\' => some '\\'
        | 'n' => some '\n'
        | 'r' => some '\r'
        | 't' => some '\t'
        | _ => none
      let (tail,left) ← unescape rest
      return (ch :: tail, left)
    else do
      let (tail,left) ← unescape cs
      return (c :: tail, left)

private theorem escaped (xs tail : List Char) :
    unescape (escape xs ++ tail) = some (xs,tail) := by
  induction xs with
  | nil => simp [escape]; rw [unescape.eq_def]; simp
  | cons c cs ih =>
    rw [escape]
    repeat' split
    all_goals simp_all [unescape]
    rw [unescape.eq_def]; simp_all

private def spacing (t : Token) : List Char :=
  match t with
  | .word s _ =>
    if s == "#[alaya::module]" || s == "}" then ['\n']
    else if s == "quoted{" || s == "});" || s == ")]" then "\n    ".toList
    else if s == "{" || s == ";" || s == "by_contract!({" then "\n        ".toList
    else [' ']
  | _ => [' ']

private def chars (t : Token) : List Char :=
  match t with
  | .word w _ => w.toList ++ spacing t
  | .literal s => '"' :: (escape s.toList ++ spacing t)

private theorem space_first (t : Token) (tail : List Char) :
    (spacing t ++ tail).takeWhile chunkChar = [] ∧
    (spacing t ++ tail).dropWhile chunkChar = spacing t ++ tail := by
  cases t <;> unfold spacing
  · repeat' split
    all_goals simp [chunkChar, Char.isWhitespace]
  · simp [chunkChar, Char.isWhitespace]

private def finish (t : Token) (xs : List Char) : Option (Token × List Char) :=
  if (spacing t).isPrefixOf xs then some (t, xs.drop (spacing t).length) else none

private def readOne (xs : List Char) : Option (Token × List Char) := do
  let word := String.ofList (xs.takeWhile chunkChar)
  if h : validChunk word then
    finish (.word word h) (xs.dropWhile chunkChar)
  else
    let '"' :: after := xs | none
    let (name, tail) ← unescape after
    finish (.literal (String.ofList name)) tail

private theorem finish_ok (t : Token) (xs : List Char) :
    finish t (spacing t ++ xs) = some (t,xs) := by
  simp [finish, List.isPrefixOf_iff_prefix]

private theorem read_one (t : Token) (xs : List Char) :
    readOne (chars t ++ xs) = some (t,xs) := by
  cases t with
  | word s h =>
    have sep := space_first (.word s h) xs
    simp only [readOne, chars, List.append_assoc, List.takeWhile_append_of_pos h.2,
      List.dropWhile_append_of_pos h.2, sep.1, sep.2, List.append_nil, String.ofList_toList,
      h, ↓reduceDIte, finish_ok]
  | literal s =>
    have no : ¬ validChunk "" := by decide
    simp [readOne, chars, chunkChar, no, escaped, finish_ok]

def render (ts : Tokens) := String.ofList (ts.flatMap chars)

private def scan : Nat → List Char → Tokens → Option Tokens
  | _, [], acc => some acc.reverse
  | 0, _::_, _ => none
  | n+1, xs, acc => do
    let (x, rest) ← readOne xs
    scan n rest (x::acc)

def tokenize (source : String) := scan source.length source.toList []

private theorem nonempty (t : Token) : chars t ≠ [] := by
  cases t with
  | word s h => simp [chars, h.1]
  | literal => simp [chars]

private theorem scan_tokens {n : Nat} (ts acc : Tokens) (fuel : ts.length ≤ n) :
    scan n (ts.flatMap chars) acc = some (acc.reverse ++ ts) := by
  induction ts generalizing n acc with
  | nil => simp [scan]
  | cons t ts ih =>
    cases n with
    | zero => simp at fuel
    | succ n =>
      rw [List.flatMap_cons, scan.eq_def]
      have ok := read_one t (ts.flatMap chars)
      cases rest : chars t ++ ts.flatMap chars with
      | nil => simp [nonempty] at rest
      | cons c cs =>
        rw [rest] at ok
        simp only [ok]
        simpa using ih (t :: acc) (Nat.le_of_succ_le_succ fuel)

theorem tokenize_render (ts : Tokens) : tokenize (render ts) = some ts := by
  have bound : ts.length ≤ (ts.flatMap chars).length := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have pos : 0 < (chars t).length := List.length_pos_iff.mpr (nonempty t)
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      omega
  simpa [tokenize, render] using scan_tokens ts [] bound

run_meta Alaya.Language.audit [``tokenize_render, ``index_read]

end Alaya.Evidence.Surface
