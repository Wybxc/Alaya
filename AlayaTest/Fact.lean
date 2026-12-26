import Alaya.Proof.Replay
import Alaya.Examples.Arithmetic
import Alaya.Examples.Lists
import AlayaTest.Support

namespace AlayaTest.FactReplay
open Alaya Alaya.Examples

def allowed := [addZeroFact, validTrue]
#guard (replayFact allowed Inputs.addZero "Nat.add_zero").toOption.isSome
#guard matchesError (replayFact allowed Inputs.addZero "True.intro") .targetMismatch
#guard matchesError (replayFact allowed (.const "True") "Nat.add_zero") .targetMismatch
#guard matchesError (replayFact allowed Inputs.addZero "missing") (.unknownConst "missing")
#guard matchesError (replayFact (allowed ++ allowed) Inputs.addZero "Nat.add_zero") (.conflict "Nat.add_zero")
#guard matchesError (replayFact [appendAssoc] Inputs.addZero "List.append_assoc")
  (.arity "List.append_assoc" 1 0)

end AlayaTest.FactReplay
