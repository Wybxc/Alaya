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

theorem lookup_self (r : ValidRegistry I) (c : ConstKey r.sig) :
    r.lookup c.val.id = some c := by
  obtain ⟨d, hd⟩ := c
  obtain ⟨e, he, rfl⟩ := r.decl_mem.mp hd
  unfold lookup
  rw [show r.index.lookup e.decl.id = some ⟨e, he⟩ from r.index.lookup_self ⟨e, he⟩]
  rfl

def resolver (r : ValidRegistry I) : Resolver r.sig :=
  ⟨r.types.lookup, r.lookup⟩

/-- Membership with the right key and completeness determine the exact result
of linear search, including the failure case. -/
private theorem lookup_eq_resolve {α : Type} {xs : List α} (key : α → Id)
    (f : Id → Option {x // x ∈ xs})
    (sound : ∀ id x, f id = some x → key x.val = id)
    (complete : ∀ x : {x // x ∈ xs}, f (key x.val) = some x)
    (id : Id) : f id = resolve key id xs := by
  unfold resolve
  cases h : xs.attach.find? (fun x => key x.val == id) with
  | some x =>
    have test := List.find?_some h
    have k : key x.val = id := beq_iff_eq.mp test
    exact k ▸ complete x
  | none =>
    cases e : f id with
    | none => rfl
    | some x =>
      exact False.elim (List.find?_eq_none.mp h x (List.mem_attach xs x)
        (beq_iff_eq.mpr (sound id x e)))

/-- Any validated snapshot, regardless of how it was constructed, presents
exactly the same resolver as the original list-based implementation. -/
theorem resolver_eq_linear (r : ValidRegistry I) : r.resolver = Resolver.linear r.sig := by
  apply (Resolver.mk.injEq ..).mpr
  constructor
  · funext id
    exact lookup_eq_resolve TypeDecl.id r.types.lookup
      (fun _ _ h => r.types.lookup_key h) r.types.lookup_self id
  · funext id
    apply lookup_eq_resolve Decl.id r.lookup _ r.lookup_self id
    intro name x h
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    exact r.index.lookup_key he

theorem check_eq_linear (r : ValidRegistry I) (n : Nat) (Γ : Ctx r.sig n) (t : Raw) :
    r.resolver.check n Γ t = check r.sig n Γ t := by
  rw [r.resolver_eq_linear]
  rfl

theorem checkAs_eq_linear (r : ValidRegistry I) (n : Nat) (Γ : Ctx r.sig n) (t : Raw)
    (a : Ty S n) : r.resolver.checkAs n Γ t a = checkAs r.sig n Γ t a := by
  rw [r.resolver_eq_linear]
  rfl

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

theorem entry_of_mem (r : ValidRegistry I) (c : ConstKey r.sig) (e : Entry I)
    (he : e ∈ r.library.entries) (hd : e.decl = c.val) : (r.entry c).val = e := by
  have hit := (r.index.spec c.val.id e).mpr ⟨he, congrArg Decl.id hd⟩
  unfold entry
  split
  · rename_i v hv
    exact Option.some.inj (hv.symm.trans hit)
  · rename_i hv
    rw [hv] at hit
    contradiction

theorem entry_mem (r : ValidRegistry I) (c : ConstKey r.sig) :
    (r.entry c).val ∈ r.library.entries := by
  obtain ⟨e, he, hd⟩ := r.decl_mem.mp c.property
  rw [r.entry_of_mem c e he hd]
  exact he

private def typedValue {d : Decl S} (e : {v : Entry I // v.decl = d}) :
    (η : TyEnv d.scheme.params) → d.scheme.body.interp I η :=
  e.property ▸ e.val.value

def interp (r : ValidRegistry I) : Interpretation r.sig where
  types := I
  value c := typedValue (r.entry c)

/-- Across snapshots, the same entry has the same typed interpretation. -/
theorem value_eq (r t : ValidRegistry I) {d : Decl S} (a : d ∈ r.decls) (b : d ∈ t.decls)
    (h : (r.entry ⟨d, a⟩).val ∈ t.library.entries) :
    r.interp.value ⟨d, a⟩ = t.interp.value ⟨d, b⟩ := by
  have he := t.entry_of_mem ⟨d, b⟩ _ h (r.entry ⟨d, a⟩).property
  exact congrArg (typedValue (I := I) (d := d)) (Subtype.ext he.symm)

end ValidRegistry
end Alaya
