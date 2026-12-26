import Svr.Proof.Surface.Operation

/-! Names at every scope are recovered from the preceding declarations.
Only an arbitrary-value binder increases the number of bound values. -/
namespace Svr.Evidence.Surface
open Alaya Alaya.Proof Alaya.Evidence

abbrev Table := Nat → Vars

def empty : Table := fun _ => ⟨[], by simp⟩

def extend (table : Table) (i parent : Nat) (a : Parameter) : Table :=
  let locals := table parent
  let child := match a with
    | .arbitrary _ => locals.enter i
    | .assume _ => locals
  fun j => if j = i + 1 then child else table j

def parameter (v : Vars) : Extension → Tokens
  | .variableOf a => key "arbitrary::<" :: printTy a ++ [key ">()"]
  | .assumption p => key "assume(" :: term v 0 p ++ [key ")"]

def readParameter (v : Vars) : Reader Parameter := do
  match ← word with
  | "arbitrary::<" =>
    let a ← bounded readTy
    expect (key ">()")
    return .arbitrary a
  | "assume(" =>
    let x ← bounded (readTerm v 0)
    expect (key ")")
    return .assume x
  | _ => failure

theorem parameter_read (v : Vars) (a : Extension) (ts : Tokens) :
    (readParameter v).run (parameter v a ++ ts) = some (param a, ts) := by
  cases a <;>
    simp only [parameter, List.append_assoc, List.cons_append, List.nil_append, param, readParameter,
      StateT.run_bind, read_word, option_ok, ty_read, term_read, read_expect, read_return]

def within : Nat → Tokens → Tokens
  | 0, xs => xs
  | s+1, xs => key "within(" :: indexed 's' s :: key "," :: xs ++ [key ")"]

private def locate : Reader Nat
  | .word "within(" _ :: ts => ((do
    let n ← readIndex 's'
    expect (key ",")
    return n + 1) : Reader Nat).run ts
  | ts => some (0,ts)

private def leave : Nat → Reader Unit
  | 0 => pure ()
  | _+1 => expect (key ")")

def readWithin (table : Table) (read : Vars → Reader α) : Reader (Nat × α) := do
  let id ← locate
  let value ← read (table id)
  leave id
  return (id,value)

private theorem within_ok (table : Table) (read : Vars → Reader α) (s : Nat)
    (xs : Tokens) (value : α) (ts : Tokens)
    (root : ∀ tail, locate.run (xs ++ tail) = some (0,xs ++ tail))
    (ok : ∀ tail, (read (table s)).run (xs ++ tail) = some (value,tail)) :
    (readWithin table read).run (within s xs ++ ts) = some ((s,value),ts) := by
  cases s with
  | zero =>
    rw [readWithin, within, next_ok (root _), next_ok (ok _)]
    rfl
  | succ s =>
    have start : ∀ rest, locate.run (key "within(" :: indexed 's' s :: key "," :: rest) =
        some (s + 1,rest) := by
      intro rest
      change ((do
        let n ← readIndex 's'
        expect (key ",")
        return n + 1) : Reader Nat).run _ = _
      rw [next_ok (read_index ..), next_ok (read_expect ..)]; rfl
    simp only [within, List.cons_append, List.append_assoc, List.nil_append]
    rw [readWithin, next_ok (start _), next_ok (ok _), leave, next_ok (read_expect ..)]
    rfl

theorem param_scope (table : Table) (s : Nat) (a : Extension) (ts : Tokens) :
    (readWithin table readParameter).run (within s (parameter (table s) a) ++ ts) =
      some ((s,param a),ts) := by
  apply within_ok _ _ _ _ _ _ _ (parameter_read (table s) a)
  intro tail
  cases a <;> rfl

theorem op_scope (table : Table) (s : Nat) (r : Inference) (ts : Tokens) :
    (readWithin table readOperation).run (within s (operation (table s) r) ++ ts) =
      some ((s,operator r,r.references.map (label "p")),ts) := by
  apply within_ok _ _ _ _ _ _ _ (operation_read (table s) r)
  intro tail
  cases r
  case fact id args => cases args <;> rfl
  all_goals rfl

end Svr.Evidence.Surface
