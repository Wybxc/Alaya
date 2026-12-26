import Alaya.Proof.Strategy
import Alaya.Examples.Arithmetic
import AlayaTest.Support

namespace AlayaTest.Strategy
open Alaya Alaya.Strategy Alaya.Examples

def facts := [validTrue, addZeroFact]
def task : Goal := .both (.atom Inputs.addZero) (.atom (.const "True"))
def search := allGoals (first [
  whenSymbol (fun v => v.id == "Forall" && v.params == [Inputs.N] && v.args.length == 1)
    (applyFact "Nat.add_zero"),
  whenSymbol (fun v => v.id == "True") (applyFact "True.intro")])

#guard (run facts search task).bind Except.toOption |>.isSome
#guard (run facts (first []) task).isNone
#guard (match run facts (allGoals (applyFact "True.intro")) task with
  | some (.error .targetMismatch) => true
  | _ => false)
#guard (match replay facts task (.useFact "Nat.add_zero") with
  | .error .targetMismatch => true
  | _ => false)

end AlayaTest.Strategy
