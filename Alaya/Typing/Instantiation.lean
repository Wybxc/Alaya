import Alaya.Typing.Error

/-! Substitute explicit type arguments in untrusted input before checking it. -/

namespace Alaya

mutual
/-- Substitute type parameters simultaneously. Supplied types refer to the caller's scope. -/
def RawTy.instantiate (args : List RawTy) : RawTy → Result RawTy
  | .param i =>
    match args[i]? with
    | some a => .ok a
    | none => .error (.typeParam i args.length)
  | .prop => .ok .prop
  | .arr a b => do return .arr (← a.instantiate args) (← b.instantiate args)
  | .ctor id ts => do return .ctor id (← ts.instantiate args)

def RawArgs.instantiate (args : List RawTy) : RawArgs → Result RawArgs
  | .nil => .ok .nil
  | .cons a ts => do return .cons (← a.instantiate args) (← ts.instantiate args)
end

def Raw.instantiateTypes (args : List RawTy) : Raw → Result Raw
  | .var i => .ok (.var i)
  | .const id ts => do return .const id (← ts.mapM (RawTy.instantiate args))
  | .app f x => do return .app (← f.instantiateTypes args) (← x.instantiateTypes args)
  | .lam a t => do return .lam (← a.instantiate args) (← t.instantiateTypes args)

end Alaya
