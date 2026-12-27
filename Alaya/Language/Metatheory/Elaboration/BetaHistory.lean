import Alaya.Language.Metatheory.Elaboration.Beta
import Alaya.Proof.History

/-! Follow an explicit beta row from a successful public validation
back to its terms in the original claim. -/

namespace Alaya.Language.Beta
open Alaya Alaya.Proof Alaya.Proof.Acceptance

variable {env : Proof.Environment} {q : Claim} {session : Session} {w w' : World}
    {name : Lean.Name} {decl : Lean.Declaration} {t : RawTy} {x y : Raw} {fuel : Nat}

def AgreeAt {s : Signature} {n : Nat} (Γ : Ctx s n) (t : RawTy) (x y : Raw) : Prop :=
  ∃ (a : Ty s.types n) (u v : Term s n Γ a),
    a.erase = t ∧ u.erase = x ∧ v.erase = y ∧
    ∀ I η (ρ : Env I η Γ), denote I η ρ u = denote I η ρ v

theorem AgreeAt.agree {s : Signature} {n : Nat} {Γ : Ctx s n}
    (h : AgreeAt Γ t x y) : Agree Γ x y := by
  obtain ⟨a, u, v, _, hx, hy, eq⟩ := h
  exact ⟨a, u, v, hx, hy, eq⟩

private def HasType {s : Signature} {n : Nat} (Γ : Ctx s n) (x : Raw) (t : RawTy) : Prop :=
  ∃ (a : Ty s.types n) (u : Term s n Γ a), u.erase = x ∧ a.erase = t

private theorem inferred {s : Signature} {d : AtStep s} (h : d.typeOf x = .ok t) :
    HasType d.vars x t := by
  unfold AtStep.typeOf at h
  cases e : d.resolver.check _ d.vars x with
  | error err => rw [e] at h; contradiction
  | ok term =>
    rw [e] at h
    cases h
    exact ⟨term.ty, term.term, term.faithful, rfl⟩

def Judgment (env : Proof.Environment) (q : Claim) (t : RawTy) (x y : Raw) : Prop :=
  q.target = equality t x y ∧
    ∃ (reg : ValidRegistry env.model) (Γ : Ctx reg.sig q.params), env.registry q = .ok reg ∧
      q.context.vars.mapM (RawTy.checkUsing reg.resolver.types q.params) = .ok Γ ∧
      AgreeAt Γ t x y

/-- This quantifies over the resolver built from the supplied library
and claim, including local definitions. There are no separate success
premises for checking the operands or the instructions. -/
theorem validated
    (ok : Runs session (validate env q (derivation t x y fuel) name) w (.ok decl) w') :
    Judgment env q t x y := by
  obtain ⟨reg, tr, _, _, _, registry, size, _, ⟨history⟩⟩ := validated_history ok
  obtain ⟨c, visit⟩ := history.retrieve (i := 1) (x := ⟨0, .convert (equality t x y) 0 fuel⟩)
    rfl history.conclusion
  have conversion : c.infer (.convert (equality t x y) 0 fuel) =
      .ok (history.final.statement, history.final.proof) := visit.inferred
  obtain ⟨h, _, cite, _⟩ := c.convert_iff.mp conversion
  obtain ⟨_, _, earlier, prior⟩ :=
    history.reference visit (j := 0) (y := ⟨0, .refl x⟩) rfl cite
  obtain ⟨typeOf, result, _, agree⟩ := checked_inputs c reg.types.unique reg.unique earlier
    prior.inferred cite conversion
  have arity : c.tr.params.size = q.params := by rw [visit.translation, size]
  have original : ∃ Γ : Ctx reg.sig c.tr.params.size,
      q.context.vars.mapM (RawTy.checkUsing reg.resolver.types c.tr.params.size) = .ok Γ ∧
      Agree Γ x y := ⟨c.vars, history.root_variables visit rfl, agree⟩
  rw [arity] at original
  obtain ⟨Γ, vars, eq⟩ := original
  have firstArity : earlier.tr.params.size = q.params := by rw [prior.translation, size]
  have first : ∃ Δ : Ctx reg.sig earlier.tr.params.size,
      q.context.vars.mapM (RawTy.checkUsing reg.resolver.types earlier.tr.params.size) = .ok Δ ∧
      HasType Δ x t := ⟨earlier.vars, history.root_variables prior rfl, inferred typeOf⟩
  rw [firstArity] at first
  obtain ⟨Δ, vars', a, u, hx, ht⟩ := first
  rw [vars] at vars'
  cases vars'
  obtain ⟨b, v, z, hv, hz, same⟩ := eq
  cases Congruence.same_type reg.types.unique reg.unique u v (hx.trans hv.symm)
  exact ⟨history.target.symm.trans result, reg, Γ, registry, vars, a, v, z, ht, hv, hz, same⟩

run_meta Alaya.Language.audit [``validated, ``AgreeAt.agree, ``validated_history]
#print axioms validated

end Alaya.Language.Beta
