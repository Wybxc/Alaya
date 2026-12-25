import Alaya.Check

/-! Linking checks public descriptors, then selects implementations from a fixed registry.
Clients can name declarations but cannot provide their meanings. -/
namespace Alaya

structure Descriptor where
  id : Id
  name : String
  native : String
  params : Nat
  body : RawTy
  deriving Repr, BEq, DecidableEq

def Decl.describe {S : TypeSig} (d : Decl S) : Descriptor :=
  ⟨d.id, d.name, d.native, d.scheme.params, d.scheme.body.erase⟩

structure Manifest where
  types : List TypeDecl := []
  consts : List Descriptor := []
  deriving Repr, BEq, DecidableEq

private def insertUnique {α : Type} [DecidableEq α] (key : α → Id)
    (xs : List α) (x : α) : Result (List α) := do
  match xs.find? (fun y => key y == key x) with
  | none => return xs ++ [x]
  | some y => if x = y then return xs else throw (.conflict (key x))

/-- Validate both inputs, including duplicates within one side. -/
def Manifest.merge (a b : Manifest) : Result Manifest := do
  let ts ← (a.types ++ b.types).foldlM (insertUnique TypeDecl.id) []
  let cs ← (a.consts ++ b.consts).foldlM (insertUnique Descriptor.id) []
  return ⟨ts, cs⟩

variable {S : TypeSig} {I : TypeInterp S}

structure Entry (I : TypeInterp S) where
  decl : Decl S
  value : (η : TyEnv decl.scheme.params) → decl.scheme.body.interp I η

structure Library (I : TypeInterp S) where
  entries : List (Entry I)

namespace Library

def sig (L : Library I) : Signature := ⟨S, L.entries.map Entry.decl⟩

def manifest (L : Library I) : Manifest := ⟨S, L.entries.map fun e => e.decl.describe⟩

private def select (es : List (Entry I)) (d : Decl S) (ok : d ∈ es.map Entry.decl) :
    (η : TyEnv d.scheme.params) → d.scheme.body.interp I η :=
  match es with
  | [] => False.elim (List.not_mem_nil ok)
  | e :: tail =>
    if h : d = e.decl then h.symm ▸ e.value
    else select tail d ((List.mem_cons.mp ok).resolve_left h)

def interp (L : Library I) : Interpretation L.sig where
  types := I
  value c := select L.entries c.val c.property

/-- A linked module uses the catalog's type universe. Term declarations form a
    checked subset. An exact native binding is required even at equal types. -/
def validate (catalog : Library I) (input : Manifest) : Result Manifest := do
  let validated ← input.merge {}
  let _ ← catalog.manifest.merge {}
  for ty in validated.types do
    let some expected := S.find? (fun t => t.id == ty.id) | throw (.unknownType ty.id)
    if ty ≠ expected then throw (.badNative ty.id)
  for t in S do
    if !(validated.types.any fun d => d.id == t.id) then throw (.unknownType t.id)
  for d in validated.consts do
    let some e := catalog.entries.find? (fun e => e.decl.id == d.id) |
      throw (.unknownConst d.id)
    if d ≠ e.decl.describe then throw (.badNative d.id)
    let _ ← d.body.check validated.types d.params
    pure ()
  return validated

def link (catalog : Library I) (input : Manifest) : Result (Library I) :=
  match catalog.validate input with
  | .error err => .error err
  | .ok m => .ok ⟨m.consts.filterMap fun d =>
      catalog.entries.find? (fun e => e.decl.id == d.id)⟩

end Library

/-- The theorem environment is separate from the constants. Each entry proves
    its own checked statement uniformly over all object-type parameters. -/
structure Fact {s : Signature} (J : Interpretation s) where
  id : Id
  params : Nat
  statement : Term s params [] .prop
  proof : ∀ η : TyEnv params, denote J η Env.empty statement

def Fact.replay {s : Signature} {J : Interpretation s} (f : Fact J)
    (goal : Raw) : Result Unit :=
  if f.statement.erase = goal then .ok () else .error .targetMismatch

end Alaya
