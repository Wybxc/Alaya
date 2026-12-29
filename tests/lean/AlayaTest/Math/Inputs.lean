import Laws.Math.Inputs

/-! Closed inputs and deliberately malformed terms for the language tests. -/
namespace AlayaTest.Inputs
open Alaya Alaya.Raw Laws.Math.Inputs

def B : RawTy := .con "Bool"
def L (t : RawTy) : RawTy := .con "List" [t]
def ex (a : RawTy) (p : Raw) := app (.const "Exists" [a]) (lam a p)

def addZero : Raw := all N (eq N (bin "Nat.add" (.var 0) (num 0)) (.var 0))
def even : Raw := lam N (ex N (eq N (.var 1) (bin "Nat.mul" (num 2) (.var 0))))
def evenGoal : Raw := all N (ex N
  (eq N (bin "Nat.mul" (num 2) (.var 1)) (bin "Nat.mul" (num 2) (.var 0))))
def nested : Raw := lam N (app (lam N (lam N (.var 1))) (.var 0))
def swapped : Raw := lam N (app (lam N (lam N (.var 0))) (.var 0))

def values (a : RawTy) (xs : List Raw) : Raw :=
  xs.foldr (fun x rest => bin "List.cons" x rest [a]) (.const "List.nil" [a])
def mapEven (xs : Raw) : Raw :=
  bin "List.map" (.const "Nat.evenB") xs [N, B]
def sample : Raw := mapEven (values N [num 0, num 1, num 2])
def badSample : Raw := mapEven (values B [.const "Bool.true"])
def assoc (a : RawTy) : Raw :=
  let append := fun x y => bin "List.append" x y [a]
  all (L a) (all (L a) (all (L a) (eq (L a)
    (append (append (.var 2) (.var 1)) (.var 0))
    (append (.var 2) (append (.var 1) (.var 0))))))

end AlayaTest.Inputs
