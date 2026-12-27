import Alaya.Language.Metatheory.Editing.Frames

/-! Move a pure mathematical abbreviation through a constructor
pattern without capturing a field or a lambda parameter. The branch
has already specialized the outer arguments, including the scrutinee.
Fields are inserted between earlier abbreviations and those arguments. -/
namespace Alaya.Language.Abbreviations
open Alaya Alaya.Proof

private theorem toOption_bind {α β : Type} (x : Except String α)
    (k : α → Except String β) :
    (x >>= k).toOption = x.toOption.bind (fun a => (k a).toOption) := by
  cases x <;> rfl

/-- The interpreter either produces precisely the same term or detects
an unbound slot in both layouts. Error strings can name different indices. -/
theorem fill_insert (prior fields args : List Raw) (depth : Nat) (term : Raw) :
    (fill (prior ++ fields ++ args) depth
      (shift fields.length (prior.length + depth) term)).toOption =
    (fill (prior ++ args) depth term).toOption := by
  induction term generalizing depth with
  | const => rfl
  | var i =>
    by_cases small : i < depth
    · simp [shift, fill, small, show i < prior.length + depth by omega]
    by_cases held : i < prior.length + depth
    · simp only [shift, held, ite_true, fill, small, ite_false, List.append_assoc]
      rw [List.getElem?_append_left (show i-depth < prior.length by omega),
        List.getElem?_append_left (show i-depth < prior.length by omega)]
    · simp only [shift, held, ite_false, fill, small,
        show ¬ i + fields.length < depth by omega]
      rw [List.getElem?_append_right (show (prior ++ fields).length ≤
          i + fields.length - depth by simp; omega),
        List.getElem?_append_right (show prior.length ≤ i - depth by omega)]
      rw [show i + fields.length - depth - (prior ++ fields).length =
          i - depth - prior.length by simp; omega]
      cases args[i - depth - prior.length]? <;> rfl
  | app f x ihf ihx =>
    simp only [shift, fill, toOption_bind, ihf, ihx]
  | lam t body ih =>
    simp only [shift, fill, toOption_bind, Nat.add_assoc, ih]

def insert (count prior : Nat) : List Raw → List Raw
  | [] => []
  | e :: es => shift count prior e :: insert count (prior + 1) es

def expand (env : List Raw) : List Raw → Option (List Raw)
  | [] => some []
  | e :: es => do
    let value ← (fill env 0 e).toOption
    return value :: (← expand (value :: env) es)

theorem expand_insert (prior fields args defs : List Raw) :
    expand (prior ++ fields ++ args) (insert fields.length prior.length defs) =
    expand (prior ++ args) defs := by
  induction defs generalizing prior with
  | nil => rfl
  | cons e es ih =>
    have same := fill_insert prior fields args 0 e
    simp only [Nat.add_zero] at same
    rw [insert, expand, expand, same]
    cases (fill (prior ++ args) 0 e).toOption with
    | none => rfl
    | some x =>
      have tail := ih (x :: prior)
      simp only [List.cons_append, List.length_cons] at tail
      simp only [bind, Option.bind, tail]

open Intent

def wrap (locations : Nat → Site) : List Raw → Code → Code
  | [], rest => rest
  | e :: es, rest => .letE (locations 0) e (wrap (fun i => locations (i+1)) es rest)

def enter (g : Context) : List Raw → Context
  | [] => g
  | x :: xs => enter ({g with terms := x :: g.terms}.afterEvidence.down "next") xs

theorem enter_terms (g : Context) (xs : List Raw) :
    (enter g xs).terms = xs.reverse ++ g.terms := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih => simp [enter, ih, Context.down, Context.afterEvidence]

private theorem read (r : Registry) (g : Context) (fuel : Nat) (locations : Nat → Site)
    (defs values : List Raw) (ok : expand g.terms defs = some values) (rest : Code) :
    walk r (fuel + defs.length) g none (wrap locations defs rest) =
    walk r fuel (enter g values) none rest := by
  induction defs generalizing g values locations with
  | nil =>
    cases ok
    rfl
  | cons e es ih =>
    cases h : fill g.terms 0 e with
    | error msg => simp [expand, Except.toOption, h] at ok
    | ok x =>
      cases hx : expand (x :: g.terms) es with
      | none => simp [expand, Except.toOption, h, hx] at ok
      | some xs =>
        simp [expand, Except.toOption, h, hx] at ok
        subst values
        rw [wrap, List.length_cons, ← Nat.add_assoc, walk]
        simp only [h, bind, Except.bind]
        exact ih _ _ _ hx

/-- In the actual requirement reader, the shifted prefix is transparent
to the remaining code under the extended lexical context. Every site and
every permission in that continuation still matters. -/
theorem frame (r : Registry) (g : Context) (fuel : Nat) (locations : Nat → Site)
    (prior fields args defs values : List Raw)
    (scope : g.terms = prior ++ fields ++ args)
    (ok : expand (prior ++ args) defs = some values) :
    Frame (walk r (fuel + defs.length) g none)
      (wrap locations (insert fields.length prior.length defs)) (walk r fuel (enter g values) none) := by
  have size (n k : Nat) (xs : List Raw) : (insert n k xs).length = xs.length := by
    induction xs generalizing k <;> simp [insert, *]
  apply Frame.same
  intro rest
  rw [← size fields.length prior.length defs]
  exact read _ _ _ _ _ _ (by rw [scope, expand_insert, ok]) rest

run_meta Alaya.Language.audit [``fill_insert, ``expand_insert, ``enter_terms, ``frame]
#print axioms frame

end Alaya.Language.Abbreviations
