import Svr.Logic.Typing.Placement

/-! Logical projections are finite observations of a frame. An observation
is usable only at initialized locations and must agree with physical
loads there. Updating an observation requires an actual write rule. -/
namespace Svr.Logic
open Svr.Semantics Svr.Rust

def gather (s : Values) (ids : List Nat) := ofFields (ids.map s.get)

def patch (n : Nat) (s : Values) (ids : List Nat) (vs : List Int) : Values :=
  ofFields ((List.range n).map fun i =>
    if i ∈ ids then (ofFields vs) (ids.idxOf i) else s i)

theorem get_patch (n : Nat) (s : Values) (ids : List Nat) (vs : List Int) (i : Nat) :
    patch n s ids vs i =
      if i < n then (if i ∈ ids then (ofFields vs) (ids.idxOf i) else s i) else 0 := by
  by_cases bound : i < n
  · simp [patch, ofFields, Values.get, bound]
  · simp [patch, ofFields, Values.get, bound]

theorem get_gather (s : Values) (ids : List Nat) (i : Nat) :
    gather s ids i = (ids[i]?.map s.get).getD 0 := by simp [gather, ofFields, Values.get]

theorem get_snapshot (s : Values) (n : Nat) (vs : List Int) (i : Nat) :
    ofFields (snapshot s 0 n ++ vs) i =
      if i < n then s i else ofFields vs (i-n) := by
  by_cases bound : i < n
  · have left : i < (snapshot s 0 n).length := by simpa [snapshot] using bound
    simp only [ofFields, Values.get, List.getElem?_append_left left]
    simp [snapshot,bound,Values.get]
  · have right : (snapshot s 0 n).length ≤ i := by simp [snapshot]; omega
    simp only [ofFields, Values.get, List.getElem?_append_right right]
    simp [bound,snapshot]

namespace Memory
variable {h t : Radium.Heap} {xs ys : Fields} {ids init : List Nat} {s : Values} {i : Nat}

/-- The physical contents of every initialized field are known and valid. -/
def Knows (h : Radium.Heap) (xs : Fields) (init : List Nat) (s : Values) : Prop :=
  ∀ i ∈ init, Fields.load h xs i = some (s i)

structure Holds (b : Body) (f : Frame) (h : Radium.Heap) (c : Control) (s : Values) : Prop where
  types : f.fields.map Field.type = b.fields
  ready : Ready h f.fields
  known : Knows h f.fields c.storage.initialized s
  old : ∀ x ∈ f.fields.take b.cfg.signature.ownedTypes.length, Before f.first x.region
  placed : Placed (frameObjects b) f.fields

theorem Knows.subset (k : Knows h xs init s) (sub : ids ⊆ init) :
    Knows h xs ids s := fun i hi => k i (sub hi)

theorem Knows.field (k : Knows h xs init s) (mem : i ∈ init) :
    ∃ x, xs[i]? = some x ∧ x.load h = some (s i) :=
  Option.bind_eq_some_iff.mp (k i mem)

theorem Knows.select (k : Knows h xs init s) (sel : Selects xs ids ys) (all : ids ⊆ init) :
    loadFields h ys = some (ids.map s.get) := by
  refine traverse.mpr ⟨by simp [sel.1],?_⟩
  intro j x hy
  have hj := (List.getElem?_eq_some_iff.mp hy).choose
  rw [sel.1] at hj
  have src := List.getElem?_eq_getElem hj
  have eq := (sel.2 _ _ src).trans hy
  have read := k ids[j] (all (List.getElem_mem hj))
  simpa [Fields.load,eq,src] using read

theorem Knows.unchanged (k : Knows h xs init s) (a : Ready h xs)
    (sel : Selects xs ids ys) (kept : KeepsOn h t xs ys) (mem : i ∈ init) (other : i ∉ ids) :
    Fields.load t xs i = some (s i) := by
  obtain ⟨x,atX,read⟩ := k.field mem
  have hx := List.mem_of_getElem? atX
  have eq := (kept x hx (sel.other a atX other) (a.valid x hx)).2
  simp [Fields.load,atX,eq,read]

theorem Knows.cleared (k : Knows h xs init s) (a : Ready h xs)
    (sel : Selects xs ids ys) (kept : KeepsOn h t xs ys)
    {next : List Nat} (ok : ∀ i ∈ next, i ∈ init ∧ i ∉ ids) : Knows t xs next s :=
  fun i hi => k.unchanged a sel kept (ok i hi).1 (ok i hi).2

theorem Knows.changed (k : Knows h xs init s) (a : Ready h xs)
    (sel : Selects xs ids ys) (kept : KeepsOn h t xs ys)
    {vs : List Int} (stored : loadFields t ys = some vs)
    {next : List Nat} (ok : ∀ i ∈ next, i ∈ init ∨ i ∈ ids)
    {n : Nat} (size : xs.length = n) :
    Knows t xs next (patch n s ids vs) := by
  subst n
  intro i hi
  by_cases mem : i ∈ ids
  · have bound := List.idxOf_lt_length_iff.mpr mem
    rw [← sel.1] at bound
    have hy := List.getElem?_eq_getElem bound
    have hx := (sel.atIndex mem).trans hy
    obtain ⟨len,reads⟩ := traverse.mp stored
    have hv := List.getElem?_eq_getElem (show ids.idxOf i < vs.length by omega)
    have lt := (List.getElem?_eq_some_iff.mp hx).choose
    rw [get_patch, ite_eq_left lt, ite_eq_left mem]
    simp [Fields.load,hx,reads _ _ hy,ofFields,Values.get,hv]
  · have old := (ok i hi).resolve_right mem
    obtain ⟨x,hx,_⟩ := k.field old
    have lt := (List.getElem?_eq_some_iff.mp hx).choose
    rw [get_patch, ite_eq_left lt, ite_eq_right mem]
    exact k.unchanged a sel kept old mem

theorem firstFields {n : Nat} (size : n ≤ xs.length) :
    Selects xs (List.range n) (xs.take n) := by
  simpa [List.range_eq_range'] using slice xs 0 n (by omega)

theorem knows_prefix {vs : List Int} (size : vs.length ≤ xs.length)
    (read : loadFields h (xs.take vs.length) = some vs) :
    Knows h xs (List.range vs.length) (ofFields vs) := by
  intro i hi
  have lt := List.mem_range.mp hi
  have hx := List.getElem?_eq_getElem (show i < xs.length by omega)
  have ha := ((firstFields size).2 i i (by simp [lt])).symm.trans hx
  simp [Fields.load,hx,(traverse.mp read).2 _ _ ha,ofFields,Values.get,lt]

end Memory
end Svr.Logic
