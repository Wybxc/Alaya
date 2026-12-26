import Alaya.Proof.Kernel.Rules
import Alaya.Syntax.Comparison
import Alaya.Typing.Completeness
import Alaya.Transform.Soundness

/-! What a successful beta or conversion instruction says about the
original propositions. These laws are optional. Replay uses the same
instructions and still checks the generated Lean term. -/

namespace Alaya.Proof.AtStep

variable {s : Signature} (c : AtStep s)

/-- A successful normalization checked this exact raw proposition and
reached a normal form within budget. -/
theorem normal_faithful {p nf : Raw} {fuel : Nat} (ok : c.normal p fuel = .ok nf) :
    ∃ x y : Term s c.tr.params.size c.vars .prop,
      x.erase = p ∧ y.erase = nf ∧ x.normalize fuel = .normal y := by
  unfold normal at ok
  cases checked : (c.resolver.checkAs _ c.vars p .prop).mapError Wire.diagnostic with
  | error e => rw [checked] at ok; contradiction
  | ok t =>
    rw [checked] at ok
    simp only [bind, Except.bind] at ok
    cases h : t.val.normalize fuel with
    | normal result => rw [h] at ok; exact ⟨t.val, result, t.property, Except.ok.inj ok, h⟩
    | exhausted result => rw [h] at ok; contradiction

/-- Both propositions have typed representatives in the checking context
and agree at every interpretation, type instantiation and environment. -/
def Equivalent (p q : Raw) : Prop :=
  ∃ x y : Term s c.tr.params.size c.vars .prop, x.erase = p ∧ y.erase = q ∧
    ∀ I η (ρ : Env I η c.vars), denote I η ρ x = denote I η ρ y

theorem beta_sound {i : StepId} {fuel : Nat} {out : Raw} {proof : Lean.Expr}
    (ok : c.infer (.beta i fuel) = .ok (out, proof)) :
    ∃ h, c.same i = .ok h ∧ proof = h.proof ∧ c.Equivalent out h.statement := by
  rw [infer] at ok
  cases hi : c.same i with
  | error e => rw [hi] at ok; contradiction
  | ok h =>
    simp only [hi, bind, Except.bind] at ok
    cases hn : c.normal h.statement fuel with
    | error e => rw [hn] at ok; contradiction
    | ok nf =>
      rw [hn] at ok
      cases ok
      obtain ⟨x, y, hx, hy, hxy⟩ := c.normal_faithful hn
      refine ⟨h, rfl, rfl, y, x, hy, hx, ?_⟩
      intro I η ρ
      have eq := normalize_sound I η ρ x fuel
      rw [hxy] at eq
      exact eq

/-- Exact matching at the instruction boundary. In particular a stalled
normalization on either side cannot justify a conversion. -/
theorem convert_iff {p : Raw} {i : StepId} {fuel : Nat} {out : Raw} {proof : Lean.Expr} :
    c.infer (.convert p i fuel) = .ok (out, proof) ↔
    ∃ h nf, c.same i = .ok h ∧ out = p ∧ proof = h.proof ∧
      c.normal p fuel = .ok nf ∧ c.normal h.statement fuel = .ok nf := by
  constructor
  · intro ok
    rw [infer] at ok
    cases hi : c.same i with
    | error e => rw [hi] at ok; contradiction
    | ok h =>
      simp only [hi, bind, Except.bind] at ok
      cases hp : c.normal p fuel with
      | error e => rw [hp] at ok; contradiction
      | ok left =>
        simp only [hp] at ok
        cases hh : c.normal h.statement fuel with
        | error e => rw [hh] at ok; contradiction
        | ok right =>
          simp only [hh, beq_iff_eq] at ok
          split at ok
          · rename_i eq
            cases ok
            exact ⟨h, right, rfl, rfl, rfl, congrArg _ eq, hh⟩
          · contradiction
  · rintro ⟨h, nf, hi, rfl, rfl, hp, hh⟩
    simp only [infer, hi, hp, hh, bind, Except.bind, beq_self_eq_true, ↓reduceIte]
    rfl

theorem convert_sound (types : (s.types.map TypeDecl.id).Nodup)
    (consts : (s.consts.map Decl.id).Nodup) {p : Raw} {i : StepId} {fuel : Nat}
    {out : Raw} {proof : Lean.Expr} (ok : c.infer (.convert p i fuel) = .ok (out, proof)) :
    ∃ h, c.same i = .ok h ∧ out = p ∧ proof = h.proof ∧ c.Equivalent out h.statement := by
  obtain ⟨h, nf, hi, rfl, rfl, hp, hh⟩ := c.convert_iff.mp ok
  obtain ⟨x, nx, hx, ex, sx⟩ := c.normal_faithful hp
  obtain ⟨y, ny, hy, ey, sy⟩ := c.normal_faithful hh
  have unique := Term.erase_injective types consts (ex.trans ey.symm)
  refine ⟨h, hi, rfl, rfl, x, y, hx, hy, ?_⟩
  intro I η ρ
  rw [← normalize_sound I η ρ x fuel, ← normalize_sound I η ρ y fuel, sx, sy, unique]

end Alaya.Proof.AtStep
