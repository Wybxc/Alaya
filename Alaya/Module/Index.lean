import Alaya.Typing.Error

/-! A persistent ID index. The list is the logical signature. The tree supplies
a lookup with proofs in both directions, including for native implementations. -/

namespace Alaya

universe u

structure IdIndex {α : Type u} (key : α → Id) (xs : List α) where
  table : Std.TreeMap Id α
  unique : (xs.map key).Nodup
  spec : ∀ id x, table[id]? = some x ↔ x ∈ xs ∧ key x = id

namespace IdIndex

variable {α : Type u} {key : α → Id} {xs : List α}

def empty (key : α → Id) : IdIndex key [] where
  table := ∅
  unique := by simp
  spec := by simp

theorem fresh (idx : IdIndex key xs) {id : Id} (h : idx.table[id]? = none) :
    id ∉ xs.map key := by
  intro hx
  obtain ⟨x, hmem, heq⟩ := List.mem_map.mp hx
  have hit := (idx.spec id x).mpr ⟨hmem, heq⟩
  rw [h] at hit
  contradiction

/-- Extend the tree and the list together, using only a lookup for the new ID. -/
def cons (idx : IdIndex key xs) (x : α) (h : idx.table[key x]? = none) :
    IdIndex key (x :: xs) where
  table := idx.table.insert (key x) x
  unique := List.nodup_cons.mpr ⟨idx.fresh h, idx.unique⟩
  spec := by
    intro id y
    simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq]
    by_cases he : key x = id
    · subst id
      simp only [↓reduceIte]
      constructor
      · rintro ⟨⟩
        exact ⟨List.mem_cons_self, rfl⟩
      · rintro ⟨hy, hk⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · rfl
        · exact False.elim (idx.fresh h (List.mem_map.mpr ⟨y, hy, hk⟩))
    · simp only [he, ↓reduceIte, idx.spec, List.mem_cons]
      exact ⟨fun z => ⟨.inr z.1, z.2⟩, by
        rintro ⟨rfl | hy, hk⟩
        · contradiction
        · exact ⟨hy, hk⟩⟩

/-- Validate an untrusted table once. A repeated ID is always a conflict. -/
def build (key : α → Id) : (xs : List α) → Result (IdIndex key xs)
  | [] => .ok (empty key)
  | x :: xs => do
    let idx ← build key xs
    if h : idx.table[key x]? = none then return idx.cons x h
    else throw (.conflict (key x))

def lookup (idx : IdIndex key xs) (id : Id) : Option {x // x ∈ xs} :=
  match h : idx.table[id]? with
  | some x => some ⟨x, ((idx.spec id x).mp h).1⟩
  | none => none

theorem lookup_key (idx : IdIndex key xs) {id : Id} {x : {x // x ∈ xs}}
    (hit : idx.lookup id = some x) : key x.val = id := by
  unfold lookup at hit
  split at hit
  · rename_i e he
    cases hit
    exact ((idx.spec id e).mp he).2
  · contradiction

theorem lookup_self (idx : IdIndex key xs) (x : {x // x ∈ xs}) :
    idx.lookup (key x.val) = some x := by
  have h := (idx.spec _ _).mpr ⟨x.property, rfl⟩
  unfold lookup
  split
  · rename_i e he
    rw [h] at he
    cases he
    rfl
  · rename_i he
    rw [h] at he
    contradiction

end IdIndex
end Alaya
