import AlayaTest.Math.Lists
import AlayaTest.Support

open Alaya Alaya.Prelude Laws.Math.Inputs AlayaTest.Inputs

namespace AlayaTest.Registry

#guard matchesError (typeOf sig badSample) (.mismatch (L N) (L B))
#guard matchesError (typeOf sig (.const "List.map" [N])) (.arity "List.map" 2 1)
#guard matchesError (typeOf sig (.const "List.append" [B, N])) (.arity "List.append" 1 2)
#guard matchesError (typeOf sig (.const "List.nil" [.con "List"])) (.arity "List" 1 0)
#guard matchesError (typeOf sig (.const "List.magic")) (.unknownConst "List.magic")
#guard matchesError (typeOf sig (.const "Eq" [.param 0])) (.typeParam 0 0)
#guard matchesError (checkAs sig 0 [] sample nat) (.mismatch N (L B))
#guard matchesError (typeOf Arithmetic.lib.sig sample) (.unknownConst "List.map")
#guard matchesError (typeOf Lists.lib.sig addZero) (.unknownType "Nat")

#guard matchesError (Signature.mk [Arithmetic.natD, Arithmetic.natD] []).validateIds (.conflict "Nat")
#guard matchesError (Signature.mk []
  [⟨"p", "p", none, 0, .prop⟩, ⟨"p", "q", none, 0, .prop⟩]).validateIds (.conflict "p")

#guard HOL.lib.sig.types.isEmpty
#guard (Booleans.lib.sig.types.map TypeDecl.id) == ["Bool"]
#guard (Arithmetic.lib.sig.types.map TypeDecl.id) == ["Nat", "Bool"]
#guard (Lists.lib.sig.types.map TypeDecl.id) == ["List"]
#guard matchesError (typeOf Lists.lib.sig (.const "Nat.add")) (.unknownConst "Nat.add")
#guard (check Lists.lib.sig 1 [] (assoc (.param 0))).toOption.isSome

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

#guard testMerge Arithmetic.lib.manifest Lists.lib.manifest
#guard testMerge Lists.lib.manifest Arithmetic.lib.manifest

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
#guard !AlayaTest.Math.appendAssoc.matches (.const "True")
#guard (AlayaTest.Math.appendAssoc.matches (assoc (.param 0)))

end AlayaTest.Registry
