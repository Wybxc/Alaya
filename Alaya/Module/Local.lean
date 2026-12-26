import Alaya.Module.ValidRegistry
import Alaya.Module.Fact

/-! Local signatures share a type table. A link retains only the selected
implementations. Its agreement with the source registry is a proof. -/

namespace Alaya

variable {S : TypeSig} {M : TypeInterp S} {xs ys : List (Decl S)} {n : Nat}
  {Γ : Ctx ⟨S, xs⟩ n} {a : Ty S n}

/-- Forget declarations that do not occur in a term. -/
def Term.narrow {Γ : Ctx ⟨S, xs⟩ n} {a : Ty S n} (t : Term ⟨S, xs⟩ n Γ a)
    (covers : ∀ c : ConstKey ⟨S, xs⟩, c.val.id ∈ t.support → c.val ∈ ys) :
    Term ⟨S, ys⟩ n Γ a :=
  match t with
  | .var v => .var v
  | .const c args => Term.const (s := ⟨S, ys⟩) ⟨c.val, covers c (by simp [Term.support])⟩ args
  | .app f x =>
    .app (f.narrow fun c h => covers c (Std.TreeSet.mem_union_of_left h))
      (x.narrow fun c h => covers c (Std.TreeSet.mem_union_of_right h))
  | .lam b => .lam (b.narrow covers)

theorem Term.promote_narrow (t : Term ⟨S, xs⟩ n Γ a)
    (covers : ∀ c : ConstKey ⟨S, xs⟩, c.val.id ∈ t.support → c.val ∈ ys)
    (incl : ys ⊆ xs) : (t.narrow covers).promote incl = t := by
  induction t with
  | app f x ihf ihx => simp only [narrow, promote, ihf, ihx]
  | lam b ih => exact congrArg Term.lam (ih covers)
  | _ => rfl

namespace ValidRegistry

/-- Resolve precisely the requested IDs, independent of registration order. -/
private def selectDecls (r : ValidRegistry M) : (ids : List Id) →
    Result {ds : List (Decl S) // ∀ c : ConstKey r.sig, c.val.id ∈ ids → c.val ∈ ds}
  | [] => .ok ⟨[], by simp⟩
  | k :: ks =>
    match hlookup : r.lookup k with
    | none => .error (.unknownConst k)
    | some d => do
      let tail ← selectDecls r ks
      return ⟨d.val :: tail.val, by
        intro c hc
        rcases List.mem_cons.mp hc with he | he
        · have h := r.lookup_self c
          rw [he] at h
          exact List.mem_cons.mpr (.inl (congrArg Subtype.val (Option.some.inj (h.symm.trans hlookup))))
        · exact List.mem_cons_of_mem _ (tail.property c he)⟩

def dependencies (r : ValidRegistry M) (ids : IdSet) :
    Result {ds : List (Decl S) // ∀ c : ConstKey r.sig, c.val.id ∈ ids → c.val ∈ ds} := do
  let ds ← r.selectDecls ids.toList
  return ⟨ds.val, fun c h => ds.property c (Std.TreeSet.mem_toList.mpr h)⟩

/-- A checked projection. No list of unrelated entries is stored in the projection. -/
structure Link (r : ValidRegistry M) (ds : List (Decl S)) where
  entries : List (Entry M)
  index : IdIndex Entry.id entries
  aligned : entries.map Entry.decl = ds
  included : entries ⊆ r.library.entries

variable {r : ValidRegistry M} {ds : List (Decl S)}

def Link.registry (l : Link r ds) : ValidRegistry M :=
  ⟨⟨l.entries⟩, r.types, l.index, ds, l.aligned⟩

theorem Link.subset (l : Link r ds) : ds ⊆ r.decls := by
  intro d hd
  obtain ⟨e, he, hd⟩ := l.registry.decl_mem.mp hd
  exact r.decl_mem.mpr ⟨e, l.included he, hd⟩

/-- The small interpretation agrees extensionally with the full implementation. -/
theorem Link.agrees (l : Link r ds) :
    l.registry.interp = restrict l.subset r.interp := by
  unfold interp restrict
  congr 1
  funext c
  exact l.registry.value_eq r c.property (l.subset c.property)
    (l.included (l.registry.entry_mem c))

/-- Bind a saved interface to the current entries. A missing ID or changed
declaration fails before any body is instantiated. -/
def link (r : ValidRegistry M) : (ds : List (Decl S)) → Result (Link r ds)
  | [] => .ok ⟨[], .empty _, rfl, List.nil_subset _⟩
  | d :: ds => do
    let some e := r.index.lookup d.id | throw (.unknownConst d.id)
    if he : e.val.decl = d then
      let tail ← r.link ds
      match h : tail.index.table[e.val.id]? with
      | some _ => throw (.conflict d.id)
      | none =>
        return ⟨e.val :: tail.entries, tail.index.cons _ h,
          by simp only [List.map_cons, he, tail.aligned],
          List.cons_subset.mpr ⟨e.property, tail.included⟩⟩
    else throw (.conflict d.id)

end ValidRegistry

/-- A proved statement over a small, fixed interpretation. The proof still has
all its ordinary Lean dependencies. Only the direct references are relinked. -/
structure LocalFact (S : TypeSig) where
  deps : List (Decl S)
  model : Interpretation ⟨S, deps⟩
  fact : Fact model

/-- Extract a local statement once. Neither checking nor proof search is repeated. -/
def Fact.localize (r : ValidRegistry M) (f : Fact r.interp) : Result (LocalFact S) :=
  match r.dependencies f.statement.support with
  | .error e => .error e
  | .ok ⟨ds, covers⟩ =>
    match r.link ds with
    | .error e => .error e
    | .ok l =>
      let stmt := f.statement.narrow covers
      .ok ⟨ds, l.registry.interp, {
        id := f.id
        params := f.params
        statement := stmt
        proof := by
          rw [l.agrees]
          intro η
          have h := denote_promote l.subset r.interp η stmt
            (Env.empty (I := r.interp) (η := η))
            (Env.empty (I := restrict l.subset r.interp) (η := η))
            (fun v => nomatch v)
          have preserved := congrArg
            (fun t : Term r.sig f.params [] .prop => denote r.interp η Env.empty t)
            (f.statement.promote_narrow covers l.subset)
          exact h.mp (preserved.mpr (f.proof η))
      }⟩

/-- A link alone certifies the interface. Reusing a proof also requires agreement
on the statement. Materialize a global term only when a caller requests one. -/
def LocalFact.promote {r : ValidRegistry M} (f : LocalFact S)
    (link : r.Link f.deps) (h : AgreeOn f.model link.registry.interp f.fact.statement.support) :
    Fact r.interp :=
  Fact.promote link.subset r.interp
    (f.fact.transport (K := restrict link.subset r.interp) (link.agrees ▸ h))

end Alaya
