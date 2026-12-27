import Alaya.Language.Surface.Operation
import Alaya.Language.Signature

/-! Lists read from their Rust delimiters. No declaration or external
count is supplied to the reader. -/
namespace Alaya.Language.Rust.FunctionSource
open Alaya Alaya.Evidence.Surface

def many (starts : Tokens → Bool) (field : Reader α) : Nat → Reader (List α)
  | 0 => pure []
  | fuel+1 => fun ts =>
    if starts ts then
      (do
        let item ← field
        let rest ← many starts field fuel
        pure (item :: rest) : Reader (List α)).run ts
    else some ([], ts)

theorem many_ok {starts : Tokens → Bool} {read : Reader α} {put : α → Tokens}
    (item : Inverts read put)
    (present : ∀ a ts, starts (put a ++ ts) = true)
    (positive : ∀ a, 0 < (put a).length)
    (xs : List α) (ts : Tokens) (stop : starts ts = false) :
    (bounded (many starts read)).run (xs.flatMap put ++ ts) = some (xs,ts) := by
  apply bounded_ok
  induction xs with
  | nil =>
    intro n _
    cases n with
    | zero => rfl
    | succ n => simp [many, StateT.run, stop]
  | cons x xs ih =>
    intro n h
    have pos := positive x
    simp only [List.flatMap_cons, List.length_append] at h
    cases n with
    | zero => omega
    | succ n =>
      rw [List.flatMap_cons, List.append_assoc]
      change (if starts _ then _ else _) = _
      rw [ite_eq_left (present ..), next_ok (item ..), next_ok (ih _ (by omega))]
      rfl

/-- A malformed name remains distinguishable during decoding. The
public entry point rejects such declarations before replay. -/
def spelling (s : String) : Token :=
  if h : validChunk s then key s h else .literal s

def readName : Reader String := do
  match ← more with
  | .word s _ | .literal s => return s

@[simp] theorem name_ok (s : String) (ts : Tokens) :
    readName.run (spelling s :: ts) = some (s,ts) := by
  unfold spelling
  split <;> rfl

def tagged (mark : Token) : Tokens → Bool
  | _ :: t :: _ => decide (t = mark)
  | _ => false

def value (arg : String × RawTy) : Tokens :=
  spelling arg.1 :: key ":" :: printTy arg.2 ++ [key ","]

def readValue : Reader (String × RawTy) := do
  let n ← readName
  expect (key ":")
  let t ← bounded readTy
  expect (key ",")
  return (n,t)

theorem value_ok : Inverts readValue value := by
  rintro ⟨n,t⟩ ts
  simp only [value, List.append_assoc, List.cons_append, List.nil_append, readValue,
    StateT.run_bind, name_ok, option_ok, read_expect, ty_read, read_return]

def proof (v : Vars) (arg : String × Raw) : Tokens :=
  spelling arg.1 :: key ":proof!(" :: term v 0 arg.2 ++ [key "),"]

def readProof (v : Vars) : Reader (String × Raw) := do
  let n ← readName
  expect (key ":proof!(")
  let t ← bounded (Alaya.Evidence.Surface.readTerm v 0)
  expect (key "),")
  return (n,t)

theorem proof_ok (v : Vars) : Inverts (readProof v) (proof v) := by
  rintro ⟨n,t⟩ ts
  simp only [proof, List.append_assoc, List.cons_append, List.nil_append, readProof,
    StateT.run_bind, name_ok, option_ok, read_expect, term_read, read_return]

def fields (xs : List (String × RawTy)) (v : Vars) (hs : List (String × Raw)) : Tokens :=
  xs.flatMap value ++ hs.flatMap (proof v) ++ [key ")", key "->"]

def readValues := bounded (many (tagged (key ":")) readValue)
def readProofs (v : Vars) := bounded (many (tagged (key ":proof!(")) (readProof v))

@[simp] theorem values_ok (xs : List (String × RawTy)) (v : Vars) (hs : List (String × Raw))
    (ts : Tokens) :
    readValues.run (fields xs v hs ++ ts) =
      some (xs, hs.flatMap (proof v) ++ key ")" :: key "->" :: ts) := by
  simp only [fields, List.append_assoc, List.cons_append, List.nil_append]
  apply many_ok value_ok
  · intros; rfl
  · intro a; simp [value]
  · cases hs <;> rfl

@[simp] theorem proofs_ok (v : Vars) (hs : List (String × Raw)) (ts : Tokens) :
    (readProofs v).run (hs.flatMap (proof v) ++ key ")" :: key "->" :: ts) =
      some (hs,key ")" :: key "->" :: ts) := by
  apply many_ok (proof_ok v)
  · intros; rfl
  · intro a; simp [proof]
  · rfl

def permission (s : String) : Tokens := [.literal s, key ","]

def isRule : Tokens → Bool
  | .literal _ :: _ => true
  | _ => false

def readPermission : Reader String := do
  let s ← literal
  expect (key ",")
  return s

def readRules := bounded (many isRule readPermission)

theorem rules_ok (xs : List String) (ts : Tokens) :
    readRules.run (xs.flatMap permission ++ key ")]" :: ts) = some (xs, key ")]" :: ts) := by
  apply many_ok (read := readPermission)
  · intro s ts
    simp only [permission, List.cons_append, List.nil_append, readPermission,
      StateT.run_bind, read_literal, option_ok, read_expect, read_return]
  · intros; rfl
  · intros; simp [permission]
  · rfl

def generics : Nat → Tokens
  | 0 => [key "("]
  | n+1 => key "<" :: indexed 'T' 0 ::
      pieces (fun i => [indexed 'T' i]) (key ">(") ((List.range n).map Nat.succ)

def readGenerics : Reader Nat := do
  let first ← more
  if first = key "(" then return 0
  unless first = key "<" do failure
  expect (indexed 'T' 0)
  let xs ← bounded (readPieces (readIndex 'T') (key ">("))
  return xs.length + 1

theorem generics_ok (n : Nat) (ts : Tokens) :
    readGenerics.run (generics n ++ ts) = some (n,ts) := by
  cases n with
  | zero => rfl
  | succ n =>
    have ok : Inverts (readIndex 'T') (fun i => [indexed 'T' i]) :=
      fun _ _ => read_index ..
    rw [generics, List.cons_append, List.cons_append, readGenerics, next_ok (read_more ..)]
    change ((do
      expect (indexed 'T' 0)
      let xs ← bounded (readPieces (readIndex 'T') (key ">("))
      return xs.length + 1 : Reader Nat).run _ = _)
    rw [next_ok (read_expect ..), next_ok (pieces_ok ok (endMark := key ">(") (by decide) _ _)]
    simp

/-- Preserve ordinary names. Parentheses disambiguate names like x0
that the complete proof grammar otherwise treats as a numeric index. -/
def variableToken (s : String) : Token :=
  if ordinary (spelling s) then spelling s else spelling ("(" ++ s ++ ")")

def names (xs : List (String × RawTy)) : List Token :=
  xs.reverse.map (variableToken ·.1)

def varsFor (xs : List (String × RawTy)) : Vars := Vars.named (names xs)

def post (xs : List (String × RawTy)) : Option RawTy → Raw → Tokens
  | none, p => key "proof!(" :: term (varsFor xs) 0 p ++ [key ")"]
  | some t, p =>
    [key "exists!(result:"] ++ printTy t ++ key "," ::
      term (varsFor (xs ++ [("result",t)])) 0 p ++ [key ")"]

def readPost (xs : List (String × RawTy)) : Reader EvidenceType := do
  let t ← more
  if t = key "proof!(" then
    let p ← bounded (Alaya.Evidence.Surface.readTerm (varsFor xs) 0)
    expect (key ")")
    return .proves p
  else
    unless t = key "exists!(result:" do failure
    let ty ← bounded readTy
    expect (key ",")
    let p ← bounded (Alaya.Evidence.Surface.readTerm (varsFor (xs ++ [("result",ty)])) 0)
    expect (key ")")
    return .package ty p

theorem post_ok (xs : List (String × RawTy)) (r : Option RawTy) (p : Raw) (ts : Tokens) :
    (readPost xs).run (post xs r p ++ ts) = some (EvidenceType.ofOutput r p,ts) := by
  cases r with
  | none =>
    simp only [post, List.append_assoc, List.cons_append, List.nil_append, readPost,
      StateT.run_bind, read_more, option_ok, ↓reduceIte, term_read, read_expect,
      read_return, EvidenceType.ofOutput]
  | some t =>
    have ne : key "exists!(result:" ≠ key "proof!(" := by decide
    simp only [post, List.append_assoc, List.cons_append, List.nil_append, readPost,
      StateT.run_bind, read_more, option_ok, ne, ↓reduceIte, ty_read, term_read,
      read_expect, read_return, EvidenceType.ofOutput]

run_meta Alaya.Language.audit [``many_ok, ``values_ok, ``proofs_ok, ``rules_ok, ``generics_ok, ``post_ok]

end Alaya.Language.Rust.FunctionSource
