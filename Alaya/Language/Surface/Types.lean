import Alaya.Language.Surface.Lex
import Alaya.Syntax.Raw

namespace Alaya.Evidence.Surface
open Alaya

abbrev Reader (α : Type) := StateT Tokens Option α

def more : Reader Token
  | [] => none
  | t::ts => some (t,ts)

def expect (k : Token) : Reader Unit
  | [] => none
  | t::ts => if t = k then some ((),ts) else none

def literal : Reader String
  | .literal s :: ts => some (s,ts)
  | _ => none

def word : Reader String
  | .word s _ :: ts => some (s,ts)
  | _ => none

def liftOption (v : Option α) : Reader α := fun ts => v.map (·,ts)

def readNat : Reader Nat := do
  liftOption (← word).toNat?

def readIndex (c : Char) : Reader Nat := do
  liftOption ((← more).index? c)

@[simp] theorem read_more (t : Token) (ts : Tokens) : more.run (t :: ts) = some (t,ts) := rfl
@[simp] theorem read_expect (t : Token) (ts : Tokens) :
    (expect t).run (t :: ts) = some ((),ts) := ite_eq_left rfl
@[simp] theorem read_word (s : String) (h) (ts : Tokens) :
    word.run (key s h :: ts) = some (s,ts) := rfl
@[simp] theorem read_literal (s : String) (ts : Tokens) :
    literal.run (.literal s :: ts) = some (s,ts) := rfl
@[simp] theorem read_lift (a : α) (ts : Tokens) :
    (liftOption (some a)).run ts = some (a,ts) := rfl

theorem next_ok {α β : Type} {x : Reader α} {ts rest : Tokens} {a : α}
    (h : x.run ts = some (a,rest)) (f : α → Reader β) :
    (x >>= f).run ts = (f a).run rest := by
  rw [StateT.run_bind, h]; rfl

@[simp] theorem read_index (c : Char) (n : Nat) (h) (ts : Tokens) :
    (readIndex c).run (indexed c n h :: ts) = some (n,ts) := by
  rw [readIndex, next_ok (read_more ..), index_read]; rfl

@[simp] theorem read_nat (n : Nat) (ts : Tokens) :
    readNat.run (number n :: ts) = some (n,ts) := by
  rw [readNat, number, next_ok (read_word ..), Nat.toNat?_repr]; rfl

@[simp] theorem read_return (x : α) (ts : Tokens) :
    (pure x : Reader α).run ts = some (x,ts) := rfl

mutual
def printTy : RawTy → Tokens
  | .prop => [key "Prop"]
  | .param n => [indexed 'T' n]
  | .ctor id ts => key "type_symbol!(" :: .literal id :: printArgs ts
  | .arr a b => key "fn(" :: printTy a ++ key ")->" :: printTy b

def printArgs : RawArgs → Tokens
  | .nil => [key ")"]
  | .cons t ts => key "," :: printTy t ++ printArgs ts
end

mutual
def readTy : Nat → Reader RawTy
  | 0 => failure
  | fuel+1 => do
    let t ← more
    if let some i := t.index? 'T' then return .param i
    match t with
    | .word "Prop" _ => return .prop
    | .word "fn(" _ =>
      let a ← readTy fuel
      expect (key ")->")
      return .arr a (← readTy fuel)
    | .word "type_symbol!(" _ => return .ctor (← literal) (← readArgs fuel)
    | _ => failure

def readArgs : Nat → Reader RawArgs
  | 0 => failure
  | fuel+1 => do
    match ← word with
    | ")" => return .nil
    | "," => return .cons (← readTy fuel) (← readArgs fuel)
    | _ => failure
end

mutual
theorem ty_ok (a : RawTy) (ts : Tokens) {n : Nat} (h : (printTy a).length ≤ n) :
    (readTy n).run (printTy a ++ ts) = some (a,ts) := by
  cases n with
  | zero => cases a <;> simp [printTy] at h
  | succ n =>
    cases a with
    | prop => rfl
    | param i =>
      rw [printTy, List.singleton_append, readTy, next_ok (read_more ..), index_read]
      rfl
    | ctor id args =>
      simp only [printTy, List.length_cons] at h
      rw [printTy, List.cons_append, List.cons_append, readTy, next_ok (read_more ..)]
      change ((do
        let name ← literal
        let fields ← readArgs n
        pure (RawTy.ctor name fields)) : Reader RawTy).run
          (.literal id :: (printArgs args ++ ts)) = _
      rw [next_ok (read_literal ..), next_ok (args_ok args ts (by omega))]
      rfl
    | arr a b =>
      simp only [printTy, List.length_cons, List.length_append] at h
      simp only [printTy, List.append_assoc, List.cons_append]
      rw [readTy, next_ok (read_more ..)]
      change ((do
        let a ← readTy n
        expect (key ")->")
        let b ← readTy n
        pure (RawTy.arr a b)) : Reader RawTy).run _ = _
      rw [next_ok (ty_ok a _ (by omega)), next_ok (read_expect ..), next_ok (ty_ok b _ (by omega))]
      rfl

theorem args_ok (args : RawArgs) (ts : Tokens) {n : Nat} (h : (printArgs args).length ≤ n) :
    (readArgs n).run (printArgs args ++ ts) = some (args,ts) := by
  cases n with
  | zero => cases args <;> simp [printArgs] at h
  | succ n =>
    cases args with
    | nil => rfl
    | cons a as =>
      simp only [printArgs, List.length_cons, List.length_append] at h
      simp only [printArgs, List.append_assoc, List.cons_append]
      rw [readArgs, next_ok (read_word ..)]
      change ((do
        let t ← readTy n
        let rest ← readArgs n
        pure (RawArgs.cons t rest)) : Reader RawArgs).run _ = _
      rw [next_ok (ty_ok a _ (by omega)), next_ok (args_ok as _ (by omega))]
      rfl
end

end Alaya.Evidence.Surface
