import Alaya.Library.Prelude
import Alaya.Module.Fact
import Alaya.Typing.Checker

namespace AlayaTest
open Alaya Alaya.Prelude

def matchesError {α : Type u} (r : Result α) (e : Error) : Bool :=
  match r with
  | .error actual => actual == e
  | .ok _ => false

def validTrue : Fact I where
  id := "True.intro"
  params := 0
  statement := readTerm sig 0 [] (.const "True") .prop rfl
  proof _ := True.intro

end AlayaTest
