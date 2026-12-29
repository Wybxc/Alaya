import Alaya.Proof.Replay
import Validation.Math.Arithmetic
import Validation.Math.Lists
import AlayaTest.Support

namespace AlayaTest.FactReplay
open Alaya Validation.Math

def allowed := [addZeroFact, validTrue]
#guard (replay allowed Inputs.addZero (.useFact "Nat.add_zero")).toOption.isSome
#guard matchesError (replay allowed Inputs.addZero (.useFact "True.intro")) .targetMismatch
#guard matchesError (replay allowed (.const "True") (.useFact "Nat.add_zero")) .targetMismatch
#guard matchesError (replay allowed Inputs.addZero (.useFact "missing")) (.unknownFact "missing")
#guard matchesError (replay (allowed ++ allowed) Inputs.addZero (.useFact "Nat.add_zero")) (.conflict "Nat.add_zero")
#guard matchesError (replay [appendAssoc] Inputs.addZero (.useFact "List.append_assoc"))
  (.arity "List.append_assoc" 1 0)

end AlayaTest.FactReplay
