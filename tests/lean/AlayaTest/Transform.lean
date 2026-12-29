import Alaya.Library.Prelude
import Alaya.Transform.Reduction
import Alaya.Transform.Strengthen
import Alaya.Transform.Pattern
import AlayaTest.Math.Inputs

namespace AlayaTest.Transform
open Alaya Alaya.Prelude Laws.Math.Inputs AlayaTest.Inputs

def nestedTerm := readTerm sig 0 [] nested (nat ⇒ᵀ nat ⇒ᵀ nat)
#guard (match nestedTerm.normalize 0 with | .exhausted _ => true | _ => false)
#guard (match nestedTerm.normalize 1 with
  | .normal t => t.erase == .lam N (.lam N (.var 1))
  | _ => false)
def outerRef : Term sig 0 [nat] (nat ⇒ᵀ nat) := .lam (.var (.there .here))
#guard outerRef.strengthen.isNone
#guard ((outerRef.weaken (b := bool)).strengthen.map Term.erase) == some outerRef.erase

def err {α : Type} : Except MatchError α → Option MatchError
  | .error e => some e
  | .ok _ => none

def pattern : Pattern := .lam N (.app (.hole 0) (.exactTerm (.var 0)))
def body : Raw := .lam N (.app (.const "Nat.succ") (.var 0))
#guard (match Pattern.run sig 0 [] [nat ⇒ᵀ nat] pattern body with
  | .ok m => Solutions.get m.solutions 0 == some (.const "Nat.succ")
  | .error _ => false)
#guard err (Pattern.run sig 0 [] [nat] (.lam N (.hole 0)) (.lam N (.var 0))) == some (.escapesBinder 0 1)
#guard (match Pattern.run sig 0 [nat] [nat] (.lam N (.hole 0)) (.lam N (.var 1)) with
  | .ok m => Solutions.get m.solutions 0 == some (.var 0)
  | .error _ => false)
def twice : Pattern := .app (.app (.exactTerm (.const "Nat.add")) (.hole 0)) (.hole 0)
#guard (Pattern.run sig 0 [] [nat] twice (bin "Nat.add" (num 1) (num 1))).toOption.isSome
#guard err (Pattern.run sig 0 [] [nat] twice (bin "Nat.add" (num 1) (num 2))) == some (.inconsistent 0)
#guard err (Pattern.run sig 0 [] [bool] (.hole 0) (num 1)) == some (.illTyped (.mismatch B N))
#guard (Pattern.fill ([] : Solutions sig 0 []) 0 twice).isNone

end AlayaTest.Transform
