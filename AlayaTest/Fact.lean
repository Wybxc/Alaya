import Alaya.Fact
import AlayaTest.Reflection
import AlayaTest.Registry

namespace AlayaTest.FactReplay
open Alaya Alaya.Examples AlayaTest.Reflection AlayaTest.Registry

def allowed := [addZeroFact, validTrue]
#guard (replay allowed Inputs.addZero "Nat.add_zero").toOption.isSome
#guard matchesError (replay allowed Inputs.addZero "True.intro") .targetMismatch
#guard matchesError (replay allowed (.const "True") "Nat.add_zero") .targetMismatch
#guard matchesError (replay allowed Inputs.addZero "missing") (.unknownConst "missing")
#guard matchesError (replay (allowed ++ allowed) Inputs.addZero "Nat.add_zero") (.conflict "Nat.add_zero")
#guard matchesError (replay [appendAssoc] Inputs.addZero "List.append_assoc")
  (.arity "List.append_assoc" 1 0)

end AlayaTest.FactReplay
