import Alaya.Spec.Definition
import Alaya.Transform.Reduction

/-! Type instantiation and one-step unfolding of a named function at the head of a call. -/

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

variable {s : Signature} {f : SpecFn}

/-- Expand only the head constant, leaving argument application to β-reduction.
The substituted expression is closed with respect to term variables. -/
def Definition.expand (d : Definition s f) (input : Raw) (explicit : Bool := false) :
    Result Raw := do
  if f.transparency == .opaque && !explicit then throw (.opaqueDefinition f.id)
  go input
where
  go : Raw → Result Raw
    | .app fn x => do return .app (← go fn) x
    | .const id args => do
      if id != f.id then throw (.expectedCall f.id)
      if args.length != f.typeParams then throw (.arity id f.typeParams args.length)
      d.term.erase.instantiateTypes args
    | _ => .error (.expectedCall f.id)

namespace Library
variable {S : TypeSig} {I : TypeInterp S} (L : Library I) (d : Definition L.sig f)
  {n : Nat} {Γ : Ctx (L.define d).sig n} {a : Ty S n}

/-- Check the expansion in the caller's context at the original call's type. -/
def unfoldCall (call : Term (L.define d).sig n Γ a) (explicit : Bool := false) :
    Result (Term (L.define d).sig n Γ a) := do
  let raw ← d.expand call.erase explicit
  return (← checkAs (L.define d).sig n Γ raw a).val

/-- A successful unfolding preserves the call's denotation, including under binders. -/
theorem unfoldCall_sound (valid : L.sig.validateIds = .ok ())
    (call expanded : Term (L.define d).sig n Γ a) (explicit : Bool)
    (ok : L.unfoldCall d call explicit = .ok expanded)
    (η : TyEnv n) (ρ : Env (L.define d).interp η Γ) :
    denote (L.define d).interp η ρ expanded = denote (L.define d).interp η ρ call := by
  sorry

end Library
end Alaya
