import Alaya.Language.Metatheory.Elaboration.Capture

/-! Positional forwarding after resolving the active declaration. The
source form has one gap between two explicit lists of mathematical
arguments. The proof arguments have already been separated. -/
namespace Alaya.Language.Forward
open Alaya Alaya.Proof

/-- Reference to a formal in declaration order. Extra innermost slots
may include fields, abbreviations and variables bound by a local proof. -/
def formal (inner arity index : Nat) : Raw :=
  .var (inner + (arity - 1 - index))

def width (d : Law) (left right : List Raw) : Nat :=
  d.args.length - (left.length + right.length)

def insert (inner : Nat) (d : Law) (left right : List Raw) : List Raw :=
  left ++ (List.range' left.length (width d left right)).map (formal inner d.args.length) ++ right

/-- No proof search, premise selection or choice of the decreasing
argument. The original hint carries all proof expressions and restrictions. -/
def expand (inner : Nat) (d : Law) (types : List RawTy)
    (left right : List Raw) (h : Hint) : Option (Invocation × Hint) :=
  d.decreases.bind fun key =>
    if h.proofs.length = d.requires.length ∧ key < d.args.length ∧
        left.length + right.length < d.args.length ∧
        (key < left.length ∨ left.length + width d left right ≤ key) then
      some (⟨d.id, types, insert inner d left right⟩, h)
    else none

variable {d : Law} {inner key : Nat} {left right : List Raw} {h h' : Hint}
    {types : List RawTy} {c : Invocation}

theorem expand_iff : expand inner d types left right h = some (c, h') ↔
    ∃ k, d.decreases = some k ∧ h.proofs.length = d.requires.length ∧
      k < d.args.length ∧ left.length + right.length < d.args.length ∧
      (k < left.length ∨ left.length + width d left right ≤ k) ∧
      c = ⟨d.id, types, insert inner d left right⟩ ∧ h' = h := by
  cases dec : d.decreases with
  | none => simp [expand, dec]
  | some k =>
    simp only [expand, dec, Option.bind_some]
    split
    · simp_all [eq_comm]
    · rename_i bad
      simp only [Option.some.injEq, exists_eq_left', reduceCtorEq, false_iff]
      rintro ⟨a, b, c, d, _⟩
      exact bad ⟨a, b, c, d⟩

theorem width_unique (valid : expand inner d types left right h = some (c, h'))
    {n : Nat} (size : left.length + n + right.length = d.args.length) :
    n = width d left right ∧ 0 < n ∧ c.arguments.length = d.args.length ∧
      h' = h ∧ h'.proofs.length = d.requires.length := by
  obtain ⟨_, _, count, _, gap, _, rfl, rfl⟩ := expand_iff.mp valid
  simp only [insert, List.length_append, List.length_map, List.length_range', width]
  exact ⟨by omega, by omega, by omega, trivial, count⟩

private theorem unshifted (t : Raw) (k : Nat) : shift 0 k t = t := by
  induction t generalizing k with
  | var => simp [shift]
  | const => rfl
  | app _ _ left right => simp [shift, left, right]
  | lam _ _ ih => simp [shift, ih]

theorem fill_formal (locals actuals outer : List Raw) {j : Nat} (lt : j < actuals.length) :
    fill (locals ++ actuals.reverse ++ outer) 0 (formal locals.length actuals.length j) =
      .ok actuals[j] := by
  have index : actuals.length - 1 - j < actuals.length := by omega
  have back : actuals.length - 1 - (actuals.length - 1 - j) = j := by omega
  simp only [formal, fill, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.append_assoc]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa using index), List.getElem?_reverse index, back,
    List.getElem?_eq_getElem lt]
  simp [unshifted]
  rfl

/-- Names in a mathematical context are listed innermost first. Only a
reference to a bound variable can be inserted. Failure does not fall back
to a global constant, tactic or witness. -/
def lookup (scope : List String) (name : String) : Option Raw :=
  if name ∈ scope then some (.var (scope.idxOf name)) else none

theorem lookup_formal (locals names outer : List String)
    (fresh : (locals ++ names.reverse ++ outer).Nodup) {j : Nat} (lt : j < names.length) :
    lookup (locals ++ names.reverse ++ outer) names[j] =
      some (formal locals.length names.length j) := by
  let scope := locals ++ names.reverse ++ outer
  let k := locals.length + (names.length - 1 - j)
  have bound : k < scope.length := by simp [k, scope]; omega
  have get : scope[k] = names[j] := by
    have back : names.length - 1 - (names.length - 1 - j) = j := by omega
    unfold scope k
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    simp [List.getElem_reverse, back]
  have mem : names[j] ∈ scope := get ▸ List.getElem_mem bound
  change lookup scope names[j] = _
  rw [lookup, ite_eq_left mem, ← get, fresh.idxOf_getElem k bound]
  rfl

/-- Write the omitted names explicitly, using the ordinary lexical
resolution of individual value arguments. -/
def spell (scope : List String) (d : Law) (types : List RawTy)
    (left right : List Raw) (h : Hint) : Option (Invocation × Hint) := do
  let ns := d.args.map Prod.fst
  let args ← (List.range' left.length (width d left right)).mapM fun j =>
    ns[j]?.bind (lookup scope)
  return (⟨d.id, types, left ++ args ++ right⟩, h)

private theorem lookup_many (locals names outer : List String)
    (fresh : (locals ++ names.reverse ++ outer).Nodup) (js : List Nat)
    (bound : ∀ j ∈ js, j < names.length) :
    js.mapM (fun j => names[j]?.bind (lookup (locals ++ names.reverse ++ outer))) =
      some (js.map (formal locals.length names.length)) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have lt := bound j (by simp)
    rw [List.mapM_cons, List.getElem?_eq_getElem lt, Option.bind_some,
      lookup_formal locals names outer fresh lt, ih (fun i h => bound i (by simp [h]))]
    rfl

/-- Expanding an admissible gap gives exactly the same invocation and
hint as writing every skipped name. This equality precedes both readers.
It needs a fresh lexical context but no success assumption about either
planning or checking. -/
theorem explicit (locals outer : List String)
    (fresh : (locals ++ (d.args.map Prod.fst).reverse ++ outer).Nodup)
    (expanded : expand locals.length d types left right h = some (c, h')) :
    spell (locals ++ (d.args.map Prod.fst).reverse ++ outer) d types left right h =
      some (c, h') := by
  obtain ⟨_, _, _, _, _, _, rfl, rfl⟩ := expand_iff.mp expanded
  have valid : ∀ j ∈ List.range' left.length (width d left right),
      j < (d.args.map Prod.fst).length := by
    simp only [List.mem_range', width, List.length_map]
    intros
    omega
  simp only [spell, lookup_many locals _ outer fresh _ valid, List.length_map]
  rfl

/-- Source layout is prefix, gap, suffix. The position of the written
decreasing expression can lie on either side of the gap. -/
theorem key_written (expanded : expand inner d types left right h = some (c, h'))
    (dec : d.decreases = some key) :
    c.arguments[key]? = if key < left.length then left[key]?
      else right[key - (left.length + width d left right)]? := by
  obtain ⟨k, eq, _, _, _, outside, rfl, _⟩ := expand_iff.mp expanded
  cases Option.some.inj (eq.symm.trans dec)
  simp only [insert]
  split
  · rename_i lt
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left lt]
  · rename_i notLt
    rw [List.getElem?_append_right (by simp; omega)]
    simp

theorem forwarded (expanded : expand inner d types left right h = some (c, h'))
    {j : Nat} (lo : left.length ≤ j) (hi : j < left.length + width d left right) :
    c.arguments[j]? = some (formal inner d.args.length j) := by
  obtain ⟨_, _, _, _, _, _, rfl, _⟩ := expand_iff.mp expanded
  simp only [insert]
  rw [List.getElem?_append_left (by simpa), List.getElem?_append_right lo,
    List.getElem?_map, List.getElem?_range' (by omega)]
  simp [Nat.add_sub_of_le lo]

private theorem read_at {raw values slots : List Raw} {j : Nat} {term : Raw}
    (ok : raw.mapM (fill slots 0) = .ok values) (pos : raw[j]? = some term) :
    ∃ value, values[j]? = some value ∧ fill slots 0 term = .ok value := by
  induction raw generalizing j values with
  | nil => contradiction
  | cons first more ih =>
    rw [List.mapM_cons] at ok
    cases a : fill slots 0 first with
    | error => rw [a] at ok; contradiction
    | ok val =>
      cases b : more.mapM (fill slots 0) with
      | error => rw [a, b] at ok; contradiction
      | ok later =>
        rw [a, b] at ok
        cases ok
        cases j with
        | zero => cases pos; exact ⟨val, rfl, a⟩
        | succ j => exact ih (j := j) (values := later) b pos

/-- No capture. Every hidden argument is the corresponding original
value under the actual `fill` used by planning and source accounting. -/
theorem preserved {locals actuals outer args : List Raw}
    (expanded : expand locals.length d types left right h = some (c, h'))
    (arity : d.args.length = actuals.length)
    (read : c.arguments.mapM (fill (locals ++ actuals.reverse ++ outer) 0) = .ok args)
    {j : Nat} (lo : left.length ≤ j) (hi : j < left.length + width d left right) :
    args[j]? = actuals[j]? := by
  obtain ⟨_, _, _, _, short, _⟩ := expand_iff.mp expanded
  have lt : j < actuals.length := by unfold width at hi; omega
  obtain ⟨v, found, filled⟩ := read_at read (forwarded expanded lo hi)
  rw [arity, fill_formal locals actuals outer lt] at filled
  cases filled
  rw [found, List.getElem?_eq_getElem lt]

/-- Both readers see the same smaller field. The expression at the
decreasing parameter came from a written side of the gap. Every position
in the gap preserves the original value. Assumptions about name resolution
and slot layout are explicit. -/
theorem checked {f : Focus} {g : Intent.Context} {profile : Intent.Registry}
    {header : Intent.Header} {fields locals actuals outer : List Raw}
    {draft final : Draft} {out : Called} {site : Site} {name : String}
    {scope : Intent.CallScope}
    (expanded : expand locals.length d types left right h = some (c, h'))
    (dec : d.decreases = some key) (arity : d.args.length = actuals.length)
    (layout : f.slots = locals ++ actuals.reverse ++ outer)
    (slots : f.slots = g.terms)
    (index : ∀ r ∈ f.smaller, r.law.id = c.id → r.law.decreases = some key)
    (active : f.inductionId = some c.id)
    (reading : g.recursive = some (header, key, fields)) (named : header.name = c.id)
    (plan : (f.resolve c).run draft = .ok (out, final))
    (source : Intent.callScope profile g site name c h' = .ok scope) :
    h' = h ∧ h'.proofs.length = d.requires.length ∧
      ∃ args, c.arguments.mapM (fill f.slots 0) = .ok args ∧
        (∀ j, left.length ≤ j → j < left.length + width d left right →
          args[j]? = actuals[j]?) ∧
        ∃ ref ∈ f.smaller, ref.law.id = c.id ∧ ref.subject ∈ fields ∧
          ∃ term, (if key < left.length then left[key]?
            else right[key - (left.length + width d left right)]?) = some term ∧
            fill f.slots 0 term = .ok ref.subject := by
  obtain ⟨k, eq, count, bound, gap, _, shape, hint⟩ := expand_iff.mp expanded
  cases Option.some.inj (eq.symm.trans dec)
  obtain ⟨args, read, ref, mem, law, smaller, subject⟩ :=
    Capture.common_field slots index active reading named plan source
  refine ⟨hint, hint ▸ count, args, read, ?_, ref, mem, law, smaller, ?_⟩
  · intro j lo hi
    rw [layout] at read
    exact preserved expanded arity read lo hi
  · have lt : key < c.arguments.length := by
      rw [shape]
      simp only [insert, List.length_append, List.length_map, List.length_range', width]
      omega
    obtain ⟨_, atKey, found⟩ := read_at read (List.getElem?_eq_getElem lt)
    cases Option.some.inj (atKey.symm.trans subject)
    exact ⟨_, (key_written expanded dec).symm.trans (List.getElem?_eq_getElem lt), found⟩

run_meta Alaya.Language.audit [``expand_iff, ``width_unique, ``fill_formal, ``lookup_formal, ``explicit,
  ``key_written, ``forwarded,
  ``preserved, ``checked]
#print axioms width_unique
#print axioms explicit
#print axioms preserved
#print axioms checked

end Alaya.Language.Forward
