import Alaya.Language.Surface.Terms
import Alaya.Evidence.Quotation

/-! Variable-arity argument lists. Neither their lengths nor the number
of steps come from an accompanying certificate. -/
namespace Alaya.Evidence.Surface
open Alaya Alaya.Proof Alaya.Evidence

def pieces (put : α → Tokens) (endMark : Token) : List α → Tokens
  | [] => [endMark]
  | x::xs => key "," :: put x ++ pieces put endMark xs

def readPieces (read : Reader α) (endMark : Token) : Nat → Reader (List α)
  | 0 => failure
  | fuel+1 => do
    let first ← more
    if first = endMark then return []
    expectComma first
    let arg ← read
    let rest ← readPieces read endMark fuel
    return arg :: rest
where
  expectComma (t : Token) : Reader Unit := if t = key "," then pure () else failure

def Inverts (read : Reader α) (put : α → Tokens) : Prop :=
  ∀ x ts, read.run (put x ++ ts) = some (x,ts)

theorem pieces_ok {read : Reader α} {put : α → Tokens} (h : Inverts read put)
    {endMark : Token} (ne : key "," ≠ endMark) :
    Inverts (bounded (readPieces read endMark)) (pieces put endMark) := by
  intro xs ts
  apply bounded_ok
  induction xs with
  | nil =>
    intro n len
    cases n with
    | zero => simp [pieces] at len
    | succ n =>
      rw [pieces, List.singleton_append, readPieces, next_ok (read_more ..), ite_eq_left rfl]
      rfl
  | cons x xs ih =>
    intro n len
    cases n with
    | zero => simp [pieces] at len
    | succ n =>
      simp only [pieces, List.length_append, List.length_cons] at len
      simp only [pieces, List.append_assoc, List.cons_append]
      rw [readPieces, next_ok (read_more ..), ite_eq_right ne,
        readPieces.expectComma, ite_eq_left rfl, next_ok (read_return ..),
        next_ok (h x _), next_ok (ih n (by omega))]
      rfl

def valueArgs (v : Vars) := pieces (term v 0) (key ")")
def readValues (v : Vars) := bounded (readPieces (bounded (readTerm v 0)) (key ")"))

@[simp] theorem value_args (v : Vars) (xs : List Raw) (ts : Tokens) :
    (readValues v).run (valueArgs v xs ++ ts) = some (xs,ts) :=
  pieces_ok (read := bounded (readTerm v 0)) (put := term v 0)
    (term_read v) (endMark := key ")") (by decide) xs ts

def typeArgs := pieces printTy (key ">(")
def readTypes := bounded (readPieces (bounded readTy) (key ">("))

@[simp] theorem type_args (xs : List RawTy) (ts : Tokens) :
    readTypes.run (typeArgs xs ++ ts) = some (xs,ts) :=
  pieces_ok (read := bounded readTy) (put := printTy) ty_read
    (endMark := key ">(") (by decide) xs ts

def edge : Edge → Tokens
  | .fn => [key "function"]
  | .arg => [key "argument"]

def readEdge : Reader Edge := do
  match ← word with
  | "function" => return .fn
  | "argument" => return .arg
  | _ => failure

def path : List Edge → Tokens
  | [] => [key "[]"]
  | x :: xs => key "[" :: edge x ++ pieces edge (key "]") xs

def readPath : Reader (List Edge) := do
  match ← word with
  | "[]" => return []
  | "[" =>
    let x ← readEdge
    let xs ← bounded (readPieces readEdge (key "]"))
    return x :: xs
  | _ => failure

@[simp] theorem path_read (xs : List Edge) (ts : Tokens) :
    readPath.run (path xs ++ ts) = some (xs,ts) := by
  have ok : Inverts readEdge edge := by intro x ys; cases x <;> rfl
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [path, List.cons_append, List.append_assoc]
    rw [readPath, next_ok (read_word ..)]
    change ((do
      let x ← readEdge
      let rest ← bounded (readPieces readEdge (key "]"))
      pure (x :: rest)) : Reader (List Edge)).run _ = _
    rw [next_ok (ok x _), next_ok (pieces_ok ok (endMark := key "]") (by decide) xs ts)]
    rfl

def direction : Direction → Token
  | .forward => key "forward"
  | .backward => key "backward"

def readDir : Reader Direction := do
  match ← word with
  | "forward" => return .forward
  | "backward" => return .backward
  | _ => failure

@[simp] theorem dir_read (d : Direction) (ts : Tokens) :
    readDir.run (direction d :: ts) = some (d,ts) := by cases d <;> rfl

def proofId := fun n => indexed 'p' n

def readProofId : Reader String := do return label "p" (← readIndex 'p')

@[simp] theorem proof_id (n : Nat) (ts : Tokens) :
    readProofId.run (proofId n :: ts) = some (label "p" n,ts) := by
  rw [readProofId, proofId, next_ok (read_index ..)]; rfl

end Alaya.Evidence.Surface
