import Alaya.Module.Index
import Alaya.Module.Registry
import Alaya.Typing.Checker

/-! Incremental symbol resolution over an immutable library. The two lists and
their indexes are extended together. None of the proofs runs at lookup time. -/

namespace Alaya

variable {S : TypeSig} {I : TypeInterp S}

abbrev Entry.id (e : Entry I) := e.decl.id

/-- A validated snapshot with a shared type table. The declaration list is
cached so that obtaining a signature does not map over the implementations. -/
structure ValidRegistry (I : TypeInterp S) where
  library : Library I
  types : IdIndex TypeDecl.id S
  index : IdIndex Entry.id library.entries
  decls : List (Decl S)
  aligned : library.entries.map Entry.decl = decls

namespace ValidRegistry

def sig (r : ValidRegistry I) : Signature := ⟨S, r.decls⟩

theorem unique (r : ValidRegistry I) : (r.decls.map Decl.id).Nodup := by
  rw [← r.aligned, List.map_map]
  exact r.index.unique

/-- Index an existing library once, checking both namespaces for duplicate IDs. -/
def ofLibrary (lib : Library I) : Result (ValidRegistry I) :=
  match IdIndex.build TypeDecl.id S with
  | .error err => .error err
  | .ok ts => do
    let idx ← IdIndex.build Entry.id lib.entries
    return ⟨lib, ts, idx, lib.entries.map Entry.decl, rfl⟩

/-- Build a static snapshot when Lean can compute that validation succeeds. -/
def read (lib : Library I)
    (ok : (ofLibrary lib).toOption.isSome = true := by rfl) : ValidRegistry I :=
  (ofLibrary lib).toOption.get ok

/-- The result shares the old entry list, declarations and all unaffected subtrees. -/
def insert (r : ValidRegistry I) (e : Entry I) : Result (ValidRegistry I) :=
  match h : r.index.table[e.id]? with
  | some _ => .error (.conflict e.id)
  | none => .ok ⟨⟨e :: r.library.entries⟩, r.types, r.index.cons e h,
      e.decl :: r.decls, congrArg (e.decl :: ·) r.aligned⟩

theorem decl_mem (r : ValidRegistry I) {d : Decl S} :
    d ∈ r.decls ↔ ∃ e ∈ r.library.entries, e.decl = d := by
  rw [← r.aligned, List.mem_map]

theorem fresh (r : ValidRegistry I) {id : Id} (h : r.index.table[id]? = none) :
    r.sig.consts.any (fun d => d.id == id) = false := by
  refine List.any_eq_false.mpr ?_
  intro d hd he
  obtain ⟨e, he', rfl⟩ := r.decl_mem.mp hd
  exact r.index.fresh h (List.mem_map.mpr ⟨e, he', beq_iff_eq.mp he⟩)

/-- Resolve an ID with an erased membership witness. -/
def lookup (r : ValidRegistry I) (id : Id) : Option (ConstKey r.sig) :=
  (r.index.lookup id).map fun e => ⟨e.val.decl, r.decl_mem.mpr ⟨e.val, e.property, rfl⟩⟩

def resolver (r : ValidRegistry I) : Resolver r.sig :=
  ⟨r.types.lookup, r.lookup⟩

private theorem present (r : ValidRegistry I) (c : ConstKey r.sig) :
    ∃ e, r.index.table[c.val.id]? = some e ∧ e.decl = c.val := by
  obtain ⟨e, he, hd⟩ := r.decl_mem.mp c.property
  exact ⟨e, (r.index.spec _ _).mpr ⟨he, congrArg Decl.id hd⟩, hd⟩

/-- Obtain the registered implementation by ID, with the exact declared scheme. -/
def entry (r : ValidRegistry I) (c : ConstKey r.sig) : {e : Entry I // e.decl = c.val} :=
  match h : r.index.table[c.val.id]? with
  | some e => ⟨e, by
      obtain ⟨v, hv, hd⟩ := r.present c
      exact (Option.some.inj (h.symm.trans hv)) ▸ hd⟩
  | none => False.elim (by
      obtain ⟨v, hv, _⟩ := r.present c
      rw [h] at hv
      contradiction)

def interp (r : ValidRegistry I) : Interpretation r.sig where
  types := I
  value c := (r.entry c).property ▸ (r.entry c).val.value

end ValidRegistry
end Alaya
