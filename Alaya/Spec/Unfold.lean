import Alaya.Spec.Definition
import Alaya.Typing.Instantiation

/-! One-step unfolding of a named function at the head of a call. -/

namespace Alaya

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
