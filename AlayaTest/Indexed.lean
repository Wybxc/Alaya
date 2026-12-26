import Alaya.Proof.Replay
import Alaya.Spec.Definition
import AlayaTest.Support

namespace AlayaTest.Indexed
open Alaya

def idSpec : SpecFn where
  id := "id"
  typeParams := 1
  args := [.param 0]
  result := .param 0
  body := .var 0

def only : Library TypeInterp.empty :=
  ⟨[⟨⟨"True", "true", "True", 0, .prop⟩, fun _ => True⟩]⟩

def r := ValidRegistry.read only

def truth : Fact r.interp where
  id := "truth"
  params := 0
  statement := readTerm r.sig 0 [] (.const "True") .prop rfl
  proof _ := True.intro

#guard matchesError (ValidRegistry.ofLibrary (I := TypeInterp.empty)
  ⟨only.entries ++ only.entries⟩) (.conflict "True")
#guard matchesError (IdIndex.build TypeDecl.id [Arithmetic.natD, Arithmetic.natD]) (.conflict "Nat")
#guard matchesError (FactIndex.build [truth, truth]) (.conflict "truth")

#guard (match FactIndex.build [truth] with
  | .ok db =>
    (replayWith r db (.const "True") (.useFact "truth")).toOption.isSome &&
    matchesError (db.insert truth) (.conflict "truth") &&
    matchesError (replayWith r db (.const "True") (.useFact "other")) (.unknownFact "other") &&
    matchesError (replayWith r db (.const "other") (.useFact "truth")) (.unknownConst "other")
  | .error _ => false)

#guard matchesError (({ idSpec with id := "True" }).checkWith r) (.conflict "True")
#guard matchesError (({ idSpec with body := .const "bogus" }).checkWith r) (.unknownConst "bogus")
#guard matchesError (({ idSpec with args := [.con "Ghost"] }).checkWith r) (.unknownType "Ghost")
#guard (match idSpec.checkWith r with
  | .ok d =>
    match r.define d with
    | .ok q =>
      (r.lookup "id").isNone && (q.lookup "id").isSome && (q.lookup "True").isSome &&
      matchesError (idSpec.checkWith q) (.conflict "id") &&
      (q.resolver.checkAs 0 [] (.app (.const "id" [.prop]) (.const "True")) .prop).toOption.isSome
    | .error _ => false
  | .error _ => false)

#guard (match ValidRegistry.ofLibrary Prelude.lib with
  | .error _ => false
  | .ok reg =>
    let t := Raw.app (.const "List.nil" [.con "Nat"]) (.const "Nat.zero")
    let f := Raw.app (.app (.const "Nat.add") (.const "Nat.zero")) (.const "Nat.zero")
    [t, f, .const "missing", .const "List.map", .var 1, .lam .prop (.var 0)].all fun raw =>
      let original := check Prelude.sig 0 [] raw
      let indexed := reg.resolver.check 0 [] raw
      match original, indexed with
      | .ok a, .ok b => a.ty.erase == b.ty.erase && a.term.erase == b.term.erase
      | .error a, .error b => a == b
      | _, _ => false)

end AlayaTest.Indexed
