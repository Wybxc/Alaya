import Alaya.Language.Surface.Scopes

namespace Alaya.Evidence.Surface
open Alaya Alaya.Proof Alaya.Evidence

inductive Line where
  | frame (i parent : Nat) (binder : Parameter)
  | step (i context : Nat) (op : Operation)
  | result (i : Nat)

def frameLine (table : Table) (s : Scope) (i : Nat) :=
  [key "let", indexed 's' i, key "="] ++
  within s.parent (parameter (table s.parent) s.extension) ++ [key ";"]

def stepLine (table : Table) (s : Step) (i : Nat) :=
  [key "let", proofId i, key "="] ++ within s.scope (operation (table s.scope) s.rule) ++ [key ";"]

def endLine (i : Nat) := [proofId i, key "});"]

def readLine (table : Table) : Reader Line := do
  let first ← more
  if let some i := first.index? 'p' then
    expect (key "});")
    return .result i
  else
    unless first = key "let" do failure
    let name ← more
    expect (key "=")
    if let some i := name.index? 's' then
      let (parent,binder) ← readWithin table readParameter
      expect (key ";")
      return .frame i parent binder
    else
      let i ← liftOption (name.index? 'p')
      let (scope,op) ← readWithin table readOperation
      expect (key ";")
      return .step i scope op

theorem read_frame (table : Table) (s : Scope) (i : Nat) (ts : Tokens) :
    (readLine table).run (frameLine table s i ++ ts) =
      some (Line.frame i s.parent (param s.extension),ts) := by
  have start : (key "let").index? 'p' = none := rfl
  simp only [frameLine, List.append_assoc, List.cons_append, List.nil_append, readLine,
    StateT.run_bind, read_more, start, option_ok, ↓reduceIte, read_expect, read_return,
    index_read, param_scope]

theorem read_step (table : Table) (s : Step) (i : Nat) (ts : Tokens) :
    (readLine table).run (stepLine table s i ++ ts) = some (Line.step i s.scope
      (operator s.rule, s.rule.references.map (label "p")),ts) := by
  have start : (key "let").index? 'p' = none := rfl
  simp only [stepLine, List.append_assoc, List.cons_append, List.nil_append, readLine,
    StateT.run_bind, read_more, start, option_ok, ↓reduceIte, read_expect, read_return,
    proofId, index_diff 'p' 's' _ _ (by decide), index_read, read_lift, op_scope]

theorem read_end (table : Table) (i : Nat) (ts : Tokens) :
    (readLine table).run (endLine i ++ ts) = some (Line.result i,ts) := by
  simp only [endLine, List.cons_append, List.nil_append, readLine, StateT.run_bind,
    read_more, option_ok, proofId, index_read, read_expect, read_return]

def readBody (table : Table) (allowScopes : Bool) : Nat → Reader Expression
  | 0 => failure
  | n+1 => do
    match ← readLine table with
    | .frame i parent b =>
      if allowScopes then
        let rest ← readBody (extend table i parent b) true n
        return {rest with binders := ⟨label "s" i, inside parent, b⟩ :: rest.binders}
      else failure
    | .step i scope op =>
      let rest ← readBody table false n
      return {rest with lets := ⟨label "p" i, inside scope, op.1, op.2⟩ :: rest.lets}
    | .result i => return ⟨[], [], label "p" i⟩

def steps (table : Table) (result : Nat) : List (Step × Nat) → Tokens
  | [] => endLine result
  | (s,i)::xs => stepLine table s i ++ steps table result xs

def body (table : Table) (result : Nat) (xs : List (Step × Nat)) :
    List (Scope × Nat) → Tokens
  | [] => steps table result xs
  | (s,i) :: rest =>
    frameLine table s i ++ body (extend table i s.parent (param s.extension)) result xs rest

private theorem steps_read (table : Table) (mode : Bool) (result : Nat)
    (xs : List (Step × Nat)) (ts : Tokens) {n : Nat} (len : (steps table result xs).length ≤ n) :
    (readBody table mode n).run (steps table result xs ++ ts) =
      some (⟨[],xs.map bindProof,label "p" result⟩,ts) := by
  induction xs generalizing mode n with
  | nil =>
    cases n with
    | zero => simp [steps,endLine] at len
    | succ n =>
      rw [steps, readBody, next_ok (read_end ..)]
      rfl
  | cons head xs ih =>
    rcases head with ⟨s,i⟩
    cases n with
    | zero => simp [steps,stepLine] at len
    | succ n =>
      have bound : (steps table result xs).length ≤ n := by
        simp only [steps,stepLine,List.length_append,List.length_cons] at len
        omega
      rw [steps, List.append_assoc, readBody, next_ok (read_step ..)]
      simp only [StateT.run_bind, ih false bound, option_ok, read_return]
      rfl

private theorem body_read (table : Table) (result : Nat) (xs : List (Step × Nat))
    (frames : List (Scope × Nat)) (ts : Tokens) {n : Nat}
    (len : (body table result xs frames).length ≤ n) :
    (readBody table true n).run (body table result xs frames ++ ts) =
      some (⟨frames.map declare,xs.map bindProof,label "p" result⟩,ts) := by
  induction frames generalizing table n with
  | nil => exact steps_read table true result xs ts len
  | cons head frames ih =>
    rcases head with ⟨s,i⟩
    cases n with
    | zero => simp [body,frameLine] at len
    | succ n =>
      let new := extend table i s.parent (param s.extension)
      have bound : (body new result xs frames).length ≤ n := by
        simp only [body,frameLine,List.length_append,List.length_cons] at len
        dsimp [new]
        omega
      rw [body, List.append_assoc, readBody, next_ok (read_frame ..)]
      simp only [↓reduceIte, StateT.run_bind, ih (extend table i s.parent (param s.extension)) bound, option_ok, read_return]
      rfl

def printBody (d : Proof.Certificate) : Tokens :=
  body empty d.conclusion d.steps.toList.zipIdx d.scopes.toList.zipIdx

theorem read_printBody (d : Proof.Certificate) (ts : Tokens) :
    (bounded (readBody empty true)).run (printBody d ++ ts) = some (quoteProof d,ts) :=
  bounded_ok (fun _ h => body_read _ _ _ _ _ h)

run_meta Alaya.Language.audit [``operation_read, ``param_scope, ``op_scope, ``read_printBody]

end Alaya.Evidence.Surface
