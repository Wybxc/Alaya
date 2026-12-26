import Alaya.Spec.Definition
import Alaya.Typing.Completeness
import Alaya.Semantics.Instantiation
import Alaya.Module.Linking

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

private theorem Definition.fresh_id (d : Definition s f) (c : ConstKey s) : c.val.id ≠ f.id :=
  fun h => List.any_eq_false.mp d.fresh c.val c.property (beq_iff_eq.mpr h)

namespace Library
variable {S : TypeSig} {I : TypeInterp S} (L : Library I) (d : Definition L.sig f)
  {n : Nat} {Γ : Ctx (L.define d).sig n} {a : Ty S n}

/-- Check the expansion in the caller's context at the original call's type. -/
def unfoldCall (call : Term (L.define d).sig n Γ a) (explicit : Bool := false) :
    Result (Term (L.define d).sig n Γ a) := do
  let raw ← d.expand call.erase explicit
  return (← checkAs (L.define d).sig n Γ raw a).val

-- The new head of the library cannot shadow any binding used by the body.
private theorem denote_body (incl : L.sig.consts ⊆ (L.define d).sig.consts) (σ : TyEnv f.typeParams) :
    denote (L.define d).interp σ Env.empty (d.term.promote incl) =
      denote L.interp σ Env.empty d.term := by
  have agree : AgreeOn L.interp (restrict incl (L.define d).interp) d.term.support := by
    refine ⟨rfl, fun c _ τ => ?_⟩
    exact congrFun (L.value_tail (d.entry L.interp) c
      (fun e => d.fresh_id c (congrArg Decl.id e))) τ
  refine (denote_promote incl (L.define d).interp σ d.term
    (Env.empty (I := (L.define d).interp) (η := σ))
    (Env.empty (I := restrict incl (L.define d).interp) (η := σ)) (fun v => nomatch v)).trans ?_
  exact denote_congr (η := σ) d.term agree Env.empty Env.empty (fun v => nomatch v)

-- Follow the application spine. Only the head is replaced. The typed
-- arguments (including any free variables) are reused without modification.
private theorem expand_head (call : Term (L.define d).sig n Γ a) {raw : Raw}
    (ok : Definition.expand.go d call.erase = .ok raw)
    (η : TyEnv n) (ρ : Env (L.define d).interp η Γ) :
    ∃ u : Term (L.define d).sig n Γ a, u.erase = raw ∧
      denote (L.define d).interp η ρ u = denote (L.define d).interp η ρ call := by
  induction call generalizing raw with
  | var | lam => contradiction
  | app g x ih _ =>
    simp only [Term.erase, Definition.expand.go] at ok
    cases hg : Definition.expand.go d g.erase <;> rw [hg] at ok
    · contradiction
    · obtain ⟨g', eg, eq⟩ := ih hg ρ
      refine ⟨.app g' x, ?_, ?_⟩
      · rw [Term.erase, eg]
        exact Except.ok.inj ok
      · simp only [denote, eq]
  | const c args =>
    rename_i ctx
    simp only [Term.erase, Definition.expand.go] at ok
    have id : c.val.id = f.id := by
      split at ok
      · contradiction
      · rename_i h
        simpa using h
    have key : c = (⟨(d.entry L.interp).decl, List.Mem.head _⟩ : ConstKey (L.define d).sig) := by
      apply Subtype.ext
      exact (List.mem_cons.mp c.property).resolve_right fun mem => d.fresh_id ⟨c.val, mem⟩ id
    subst c
    let incl : L.sig.consts ⊆ (L.define d).sig.consts :=
      List.subset_cons_of_subset _ (List.Subset.refl _)
    obtain ⟨u, hu, sem⟩ := (d.term.promote incl).instantiateTypes_closed args ctx
    refine ⟨u, ?_, ?_⟩
    · erw [erase_promote incl d.term] at hu
      simp only [List.length_ofFn, Definition.entry, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte] at ok
      exact Except.ok.inj (hu.symm.trans ok)
    · erw [sem (L.define d).interp η ρ, denote_body L d incl, denote]
      erw [show (L.define d).interp.value ⟨(d.entry L.interp).decl, List.Mem.head _⟩ =
        (d.entry L.interp).value from L.value_head _]
      rfl

/-- A successful unfolding preserves the call's denotation, including under binders. -/
theorem unfoldCall_sound (valid : L.sig.validateIds = .ok ())
    (call expanded : Term (L.define d).sig n Γ a) (explicit : Bool)
    (ok : L.unfoldCall d call explicit = .ok expanded)
    (η : TyEnv n) (ρ : Env (L.define d).interp η Γ) :
    denote (L.define d).interp η ρ expanded = denote (L.define d).interp η ρ call := by
  obtain ⟨types, consts⟩ := Signature.nodup_of_validateIds valid
  have unique : ((L.define d).sig.consts.map Decl.id).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, consts⟩
    intro mem
    obtain ⟨c, hc, he⟩ := List.mem_map.mp mem
    exact d.fresh_id ⟨c, hc⟩ he
  unfold unfoldCall at ok
  cases e : d.expand call.erase explicit <;> rw [e] at ok
  · contradiction
  · rename_i raw
    unfold Definition.expand at e
    split at e
    · contradiction
    obtain ⟨u, hu, sem⟩ := L.expand_head d call e η ρ
    cases h : checkAs (L.define d).sig n Γ raw a with
    | error err =>
      simp only [bind, Except.bind, h] at ok
      contradiction
    | ok checked =>
      simp only [bind, Except.bind, h, pure, Except.pure, Except.ok.injEq] at ok
      rw [← ok, Term.erase_injective (s := (L.define d).sig) types unique (checked.property.trans hu.symm)]
      exact sem

end Library
end Alaya
