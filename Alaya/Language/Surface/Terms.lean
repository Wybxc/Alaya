import Alaya.Language.Surface.Types

/-! Give de Bruijn variables source names. A free value of the job is xN,
a variable introduced by a proof is sN, and local lambda binders are vN.
Assumptions do not count as values. -/
namespace Alaya.Evidence.Surface
open Alaya

/-- Header variables are read by name. A name cannot steal a bound
variable or one of the three tokens that begin a compound term. -/
def ordinary (t : Token) : Bool :=
  (t.index? 'v').isNone && (t.index? 's').isNone && (t.index? 'x').isNone &&
    t != key "(" && t != key "|" && t != key "symbol!("

structure Vars where
  scopes : List Nat := []
  distinct : scopes.Nodup := by simp
  names : List Token := []
  unique : names.Nodup := by simp
  clean : names.all ordinary = true := by simp

def Vars.named (ts : List Token) : Vars :=
  if h : ts.Nodup ∧ ts.all ordinary = true then
    {names := ts, unique := h.1, clean := h.2}
  else {}

def Vars.enter (v : Vars) (s : Nat) : Vars :=
  if h : s ∈ v.scopes then v else
    {v with scopes := s :: v.scopes, distinct := List.nodup_cons.mpr ⟨h,v.distinct⟩}

def Vars.name (v : Vars) (depth index : Nat) : Token :=
  if index < depth then indexed 'v' (depth-1-index)
  else if h : index-depth < v.scopes.length then indexed 's' v.scopes[index-depth]
  else if h : index-depth-v.scopes.length < v.names.length then
    v.names[index-depth-v.scopes.length]
  else indexed 'x' (index-depth-v.scopes.length)

def Vars.resolve (v : Vars) (depth : Nat) (t : Token) : Option Nat := do
  if let some i := t.index? 'v' then
    if i < depth then return depth - 1 - i else none
  else if let some i := t.index? 'x' then return depth + v.scopes.length + i
  else if let some i := t.index? 's' then
    if i ∈ v.scopes then return depth + v.scopes.idxOf i else none
  else if ordinary t then
    if t ∈ v.names then return depth + v.scopes.length + v.names.idxOf t else none
  else none

theorem index_diff (a b : Char) (n : Nat) (h) (ne : a ≠ b) :
    (indexed a n h).index? b = none := by
  simp only [indexed, key, Token.index?, String.toList_append, String.toList_singleton,
    List.singleton_append, ne, ↓reduceIte]

@[simp] theorem resolve_name (v : Vars) (depth i : Nat) :
    v.resolve depth (v.name depth i) = some i := by
  unfold Vars.name
  split
  · simp only [Vars.resolve, index_read]
    rw [ite_eq_left (by omega : depth - 1 - i < depth)]
    congr; omega
  split
  · rename_i below
    have mem := List.getElem_mem below
    have position := v.distinct.idxOf_getElem _ below
    simp only [Vars.resolve, index_diff 's' 'v' _ _ (by decide), index_diff 's' 'x' _ _ (by decide),
      index_read]
    rw [ite_eq_left mem, position]; congr; omega
  split
  · rename_i below
    have mem := List.getElem_mem below
    have safe := List.all_eq_true.mp v.clean _ mem
    have inv := safe
    simp [ordinary] at inv
    obtain ⟨⟨⟨⟨⟨hv,hs⟩,hx⟩,_⟩,_⟩,_⟩ := inv
    simp only [Vars.resolve, hv, hx, hs, safe, mem, ↓reduceIte, v.unique.idxOf_getElem _ below]
    congr; omega
  · simp only [Vars.resolve, index_diff 'x' 'v' _ _ (by decide), index_read]
    congr; omega

def arguments (as : List RawTy) := as.foldr RawArgs.cons .nil

@[simp] theorem arguments_list (as : List RawTy) : (arguments as).list = as := by
  induction as with
  | nil => rfl
  | cons a as ih => exact congrArg (a :: ·) ih

/-- General application uses ordinary curried Rust call syntax.
Types and logical symbols are individually escaped in the open signature. -/
def term (v : Vars) (d : Nat) : Raw → Tokens
  | .var i => [v.name d i]
  | .const id as => key "symbol!(" :: .literal id :: printArgs (arguments as)
  | .app f x => key "(" :: term v d f ++ key ")(" :: term v d x ++ [key ")"]
  | .lam a body => key "|" :: indexed 'v' d :: key ":" :: printTy a ++
      key "|" :: term v (d+1) body

def readTerm (v : Vars) (d : Nat) : Nat → Reader Raw
  | 0 => failure
  | n+1 => do
    let first ← more
    if let some i := v.resolve d first then return .var i
    match first with
    | .word "symbol!(" _ =>
      let id ← literal
      let ts ← readArgs n
      return .const id ts.list
    | .word "(" _ =>
      let f ← readTerm v d n
      expect (key ")(")
      let x ← readTerm v d n
      expect (key ")")
      return .app f x
    | .word "|" _ =>
      expect (indexed 'v' d)
      expect (key ":")
      let ty ← readTy n
      expect (key "|")
      return .lam ty (← readTerm v (d+1) n)
    | _ => failure

theorem term_ok (v : Vars) (d : Nat) (t : Raw) (ts : Tokens) {n : Nat}
    (h : (term v d t).length ≤ n) :
    (readTerm v d n).run (term v d t ++ ts) = some (t,ts) := by
  induction t generalizing n d ts with
  | var i =>
    cases n with
    | zero => simp [term] at h
    | succ n =>
      rw [term, List.singleton_append, readTerm, next_ok (read_more ..), resolve_name]
      rfl
  | const id args =>
    cases n with
    | zero => simp [term] at h
    | succ n =>
      simp only [term, List.length_cons] at h
      rw [term, List.cons_append, List.cons_append, readTerm, next_ok (read_more ..)]
      have bad : v.resolve d (key "symbol!(") = none := by
        have hs : (key "symbol!(").index? 's' = none := by
          simp only [key, Token.index?, String.reduceToList, ↓reduceIte]
          apply String.toNat?_eq_none
          apply Bool.eq_false_iff.mpr
          intro good
          have hy := (String.isNat_iff.mp good).2.1 'y' (by simp)
          revert hy
          decide
        unfold Vars.resolve
        have off : ordinary (key "symbol!(") = false := by simp [ordinary]
        rw [hs, off]
        rfl
      rw [bad]
      change ((do
        let name ← literal
        let values ← readArgs n
        pure (Raw.const name values.list)) : Reader Raw).run
          (.literal id :: (printArgs (arguments args) ++ ts)) = _
      rw [next_ok (read_literal ..), next_ok (args_ok _ _ (by omega)), arguments_list]; rfl
  | app f x ihf ihx =>
    cases n with
    | zero => simp [term] at h
    | succ n =>
      simp only [term, List.length_append, List.length_cons] at h
      simp only [term, List.append_assoc, List.cons_append, List.nil_append]
      rw [readTerm, next_ok (read_more ..)]
      change ((do
        let f ← readTerm v d n
        expect (key ")(")
        let x ← readTerm v d n
        expect (key ")")
        pure (Raw.app f x)) : Reader Raw).run _ = _
      rw [next_ok (ihf d _ (by omega)), next_ok (read_expect ..), next_ok (ihx d _ (by omega)),
        next_ok (read_expect ..)]
      rfl
  | lam a b ih =>
    cases n with
    | zero => simp [term] at h
    | succ n =>
      simp only [term, List.length_append, List.length_cons] at h
      simp only [term, List.append_assoc, List.cons_append]
      rw [readTerm, next_ok (read_more ..)]
      change ((do
        expect (indexed 'v' d)
        expect (key ":")
        let ty ← readTy n
        expect (key "|")
        pure (Raw.lam ty (← readTerm v (d+1) n))) : Reader Raw).run _ = _
      rw [next_ok (read_expect ..), next_ok (read_expect ..), next_ok (ty_ok a _ (by omega)),
        next_ok (read_expect ..), next_ok (ih _ _ (by omega))]
      rfl

/-- Supply a structural recursion budget from the remaining input.
The reader does not take the original term or its type as an oracle. -/
def bounded (read : Nat → Reader α) : Reader α :=
  fun ts => (read ts.length).run ts

theorem bounded_ok {read : Nat → Reader α} {ts chunk : Tokens} {a : α}
    (h : ∀ n, chunk.length ≤ n → (read n).run (chunk ++ ts) = some (a,ts)) :
    (bounded read).run (chunk ++ ts) = some (a,ts) :=
  h _ (by simp)

@[simp] theorem term_read (v : Vars) (t : Raw) (ts : Tokens) :
    (bounded (readTerm v 0)).run (term v 0 t ++ ts) = some (t,ts) :=
  bounded_ok (fun _ h => term_ok _ _ _ _ h)

@[simp] theorem ty_read (a : RawTy) (ts : Tokens) :
    (bounded readTy).run (printTy a ++ ts) = some (a,ts) :=
  bounded_ok (fun _ h => ty_ok _ _ h)

@[simp] theorem args_read (a : RawArgs) (ts : Tokens) :
    (bounded readArgs).run (printArgs a ++ ts) = some (a,ts) :=
  bounded_ok (fun _ h => args_ok _ _ h)

run_meta Alaya.Language.audit [``resolve_name, ``term_read, ``ty_read, ``args_read]

end Alaya.Evidence.Surface
