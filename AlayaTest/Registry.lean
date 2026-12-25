import Alaya.Examples.Lists
open Alaya Alaya.Prelude Alaya.Inputs

namespace AlayaTest.Registry

def matchesError {α : Type u} (r : Result α) (e : Error) : Bool :=
  match r with
  | .error actual => actual == e
  | .ok _ => false

#guard matchesError (typeOf sig badSample) (.mismatch (L N) (L B))
#guard matchesError (typeOf sig (.const "List.map" [N])) (.arity "List.map" 2 1)
#guard matchesError (typeOf sig (.const "List.append" [B, N])) (.arity "List.append" 1 2)
#guard matchesError (typeOf sig (.const "List.nil" [.con "List"])) (.arity "List" 1 0)
#guard matchesError (typeOf sig (.const "List.magic")) (.unknownConst "List.magic")
#guard matchesError (typeOf sig (.const "Eq" [.param 0])) (.typeParam 0 0)
#guard matchesError (checkAs sig 0 [] sample nat) (.mismatch N (L B))
#guard matchesError (typeOf arithmetic.sig sample) (.unknownConst "List.map")
#guard matchesError (typeOf sequences.sig addZero) (.unknownConst "Nat.add")

def testMerge (a b : Manifest) : Bool :=
  match a.merge b with
  | .error _ => false
  | .ok m =>
    match lib.link m with
    | .error _ => false
    | .ok l =>
      [sample, addZero, assoc N, assoc B, even].all fun raw =>
        match check l.sig 0 [] raw with
        | .error _ => false
        | .ok result => result.term.erase == raw

#guard testMerge arithmetic.manifest sequences.manifest
#guard testMerge sequences.manifest arithmetic.manifest

def fake : Manifest :=
  { lib.manifest with consts := lib.manifest.consts.map fun d =>
      if d.id == "Nat.add" then { d with native := "Nat.mul" } else d }

#guard matchesError (lib.link fake) (.badNative "Nat.add")
#guard matchesError (fake.merge lib.manifest) (.conflict "Nat.add")
#guard matchesError (lib.manifest.merge fake) (.conflict "Nat.add")
#guard matchesError (lib.link { lib.manifest with types := [⟨"Nat", 0, "Bool"⟩] })
  (.badNative "Nat")
#guard matchesError (lib.manifest.merge {types := [⟨"List", 2, "List"⟩]}) (.conflict "List")
#guard (lib.manifest.consts.filter (·.name == "true")).map (·.id) == ["True", "Bool.true"]
#guard (typeOf sig (.const "True")).toOption == some .prop
#guard (typeOf sig (.const "Bool.true")).toOption == some B
#guard matchesError (Examples.appendAssoc.replay (.const "True")) .targetMismatch
#guard (Examples.appendAssoc.replay (assoc (.param 0))).toOption.isSome

end AlayaTest.Registry
