import Alaya.Module.ValidRegistry
import Alaya.Semantics.Locality

/-! A specification function defines a new symbol in terms of a prior signature.
Its Lean implementation is obtained from the checked body. -/

namespace Alaya

/-- Control automatic expansion of calls. Explicit unfolding still requires the definition. -/
inductive Transparency where
  | transparent
  | opaque
  deriving Repr, BEq, DecidableEq

/-- A pure function declaration. Arguments are listed left to right, so variable
zero in the body denotes the last argument. Type parameters are numbered from zero. -/
structure SpecFn where
  id : Id
  typeParams : Nat := 0
  args : List RawTy := []
  result : RawTy
  body : Raw
  transparency : Transparency := .transparent
  deriving Repr, BEq, DecidableEq

def SpecFn.type (f : SpecFn) : RawTy := f.args.foldr RawTy.arr f.result

def SpecFn.expression (f : SpecFn) : Raw := f.args.foldr Raw.lam f.body

/-- A definition checked in its dependency signature, before adding its own ID. -/
structure Definition (s : Signature) (f : SpecFn) where
  ty : Ty s.types f.typeParams
  declared : ty.erase = f.type
  term : Term s f.typeParams [] ty
  faithful : term.erase = f.expression
  fresh : s.consts.any (fun d => d.id == f.id) = false

/-- The body checker is shared by bare signatures, indexed registries and local scopes. -/
def SpecFn.checkBody (f : SpecFn) {s : Signature} (r : Resolver s)
    (fresh : s.consts.any (fun d => d.id == f.id) = false) : Result (Definition s f) := do
  let expected ← f.type.checkUsing r.types f.typeParams
  let body ← r.checkAs f.typeParams [] f.expression expected
  if ht : expected.erase = f.type then return ⟨expected, ht, body.val, body.property, fresh⟩
  else throw .roundTrip

private def SpecFn.checkNew (f : SpecFn) (s : Signature) : Result (Definition s f) :=
  if h : s.consts.any (fun d => d.id == f.id) = false then
    f.checkBody (Resolver.linear s) h
  else .error (.conflict f.id)

/-- Reject duplicate identifiers, free variables, undeclared types and ill-typed bodies.
Structural recursion can be expressed through an existing eliminator. -/
def SpecFn.check (f : SpecFn) (s : Signature) : Result (Definition s f) := do
  s.validateIds
  f.checkNew s

/-- Check against a previously validated signature without visiting unrelated entries. -/
def SpecFn.checkWith {S : TypeSig} {I : TypeInterp S} (f : SpecFn) (r : ValidRegistry I) :
    Result (Definition r.sig f) :=
  match h : r.index.table[f.id]? with
  | none => f.checkBody r.resolver (r.fresh h)
  | some _ => .error (.conflict f.id)

/-- Extract a checked definition when the check is known to succeed. -/
def SpecFn.read (f : SpecFn) (s : Signature)
    (ok : (f.check s).toOption.isSome = true := by rfl) : Definition s f :=
  (f.check s).toOption.get ok

variable {s : Signature} {f : SpecFn}

/-- Interpret the body with the original declarations. The new symbol needs no host binding. -/
def Definition.entry (d : Definition s f) (I : Interpretation s) : Entry I.types where
  decl := ⟨f.id, f.id, none, f.typeParams, d.ty⟩
  value η := denote I η Env.empty d.term

/-- A new environment gives the same implementation when the direct references agree. -/
theorem Definition.entry_congr (d : Definition s f) {I J : Interpretation s}
    (h : AgreeOn I J d.term.support) :
    cast (congrArg Entry h.types) (d.entry J) = d.entry I := by
  cases I with | mk m p =>
  cases J with | mk m' q =>
  have eq : m' = m := h.types
  subst m'
  simp only [cast_eq, entry]
  congr 1
  funext η
  exact denote_congr (η := η) d.term h Env.empty Env.empty (fun v => nomatch v)

/-- Extend a library with a definition checked against that exact library signature. -/
def Library.define {S : TypeSig} {I : TypeInterp S} (L : Library I)
    (d : Definition L.sig f) : Library I :=
  ⟨d.entry L.interp :: L.entries⟩

private def Unique (s : Signature) : Prop :=
  (s.types.map TypeDecl.id).Nodup ∧ (s.consts.map Decl.id).Nodup

private theorem added {S : TypeSig} {I : TypeInterp S} {lib : Library I}
    (ok : Unique lib.sig) (d : Definition lib.sig f) : Unique (lib.define d).sig := by
  refine ⟨ok.1, List.nodup_cons.mpr ⟨?_,ok.2⟩⟩
  change f.id ∉ lib.sig.consts.map Decl.id
  intro mem
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
  have h := d.fresh
  simp only [List.any_eq_false] at h
  simpa [eq] using h x hx

/-- Check the initial library once. The freshness proof in each definition
preserves uniqueness for the rest of the dependency-ordered block. -/
private def Library.addChecked {S : TypeSig} {I : TypeInterp S} (lib : Library I)
    (ok : Unique lib.sig) : List SpecFn → Result (Library I)
  | [] => .ok lib
  | d :: ds =>
    match d.checkNew lib.sig with
    | .error err => .error err
    | .ok checked => (lib.define checked).addChecked (added ok checked) ds

def Library.defineAll {S : TypeSig} {I : TypeInterp S} (lib : Library I) :
    List SpecFn → Result (Library I)
  | [] => .ok lib
  | d :: ds =>
    match h : lib.sig.validateIds with
    | .error err => .error err
    | .ok () => lib.addChecked (Signature.nodup_of_validateIds h) (d :: ds)

/-- Interpret a monomorphic declaration at a type chosen by the consumer.
The last declaration is checked with its dependencies, then called by ID.
No implementation of the new symbol is supplied by the caller. -/
def Library.interpret {S : TypeSig} {I : TypeInterp S} (lib : Library I)
    (deps : List SpecFn) (decl : SpecFn) (expected : Ty S 0) :
    Result (expected.interp I Fin.elim0) :=
  match lib.defineAll (deps ++ [decl]) with
  | .error e => .error e
  | .ok linked => do
    let term ← checkAs linked.sig 0 [] (.const decl.id) expected
    return closed linked.interp term.val

/-- Register a checked function under this snapshot's interpretation. -/
def ValidRegistry.define {S : TypeSig} {I : TypeInterp S} (r : ValidRegistry I)
    (d : Definition r.sig f) : Result (ValidRegistry I) :=
  r.insert (d.entry r.interp)

end Alaya
