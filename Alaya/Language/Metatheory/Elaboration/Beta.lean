import Alaya.Evidence.Expression
import Alaya.Proof.Conversion
import Alaya.Language.Metatheory.Elaboration.Congruence

/-! Expose a change of notation by beta conversion. No new inference
or library lemma participates. Only the erased propositions that
the existing checker actually normalizes are compared. -/
namespace Alaya.Language.Beta
open Alaya Alaya.Proof

def expression (t : RawTy) (x y : Raw) (fuel : Nat) : Evidence.Expression where
  lets := [⟨"_step0", none, .refl x, []⟩,
    ⟨"_step1", none, .change (equality t x y) fuel, ["_step0"]⟩]
  result := "_step1"

def derivation (t : RawTy) (x y : Raw) (fuel : Nat) : Proof.Certificate :=
  ⟨#[], #[⟨0, .refl x⟩, ⟨0, .convert (equality t x y) 0 fuel⟩], 1⟩

theorem compile (t : RawTy) (x y : Raw) (fuel : Nat) :
    Evidence.elaborate (expression t x y fuel) = .ok (derivation t x y fuel) := by
  rfl

variable {s : Signature} {n : Nat} {Γ : Ctx s n}

private theorem constant {a : Ty s.types n} (f : Term s n Γ a) {k : RawTy}
    (head : f.erase = .const "Eq" [k]) : f.step = none := by
  cases f <;> first | rfl | contradiction

/-- A constant head cannot participate in a beta step. Contents of
each argument retain their own meaning throughout normalization. -/
private theorem arguments {a b : Ty s.types n}
    (f : Term s n Γ (.arr a (.arr b .prop))) {k : RawTy}
    (head : f.erase = .const "Eq" [k])
    (x : Term s n Γ a) (y : Term s n Γ b) (fuel : Nat) :
    ∃ u v, ((Term.app (.app f x) y).normalize fuel).term = .app (.app f u) v ∧
      ∀ I η (ρ : Env I η Γ),
        denote I η ρ x = denote I η ρ u ∧ denote I η ρ y = denote I η ρ v := by
  have stiff := constant f head
  have fixed : ∀ body, f ≠ .lam body := by rintro body rfl; contradiction
  have outer : ∀ (arg : Term s n Γ a) body, Term.app f arg ≠ .lam body :=
    by intro arg body h; contradiction
  induction fuel generalizing x y with
  | zero =>
    refine ⟨x, y, ?_, fun _ _ _ => ⟨rfl, rfl⟩⟩
    rw [Term.normalize]
    split <;> rfl
  | succ count ih =>
    rw [Term.normalize, Term.step.eq_5 b y (.app f x) (outer x),
      Term.step.eq_5 a x f fixed, stiff]
    cases sx : x.step with
    | some u =>
      obtain ⟨u', v', h, ok⟩ := ih u y
      refine ⟨u', v', h, ?_⟩
      intro I η ρ
      have eq := step_sound I η ρ x u sx
      exact ⟨eq.symm.trans (ok I η ρ).1, (ok I η ρ).2⟩
    | none =>
      cases sy : y.step with
      | some v =>
        obtain ⟨u', v', h, ok⟩ := ih x v
        refine ⟨u', v', h, ?_⟩
        intro I η ρ
        have eq := step_sound I η ρ y v sy
        exact ⟨(ok I η ρ).1, eq.symm.trans (ok I η ρ).2⟩
      | none => exact ⟨x, y, rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩

private theorem app_inv {z : Ty s.types n} (p : Term s n Γ z) {f x : Raw}
    (h : p.erase = .app f x) :
    ∃ (a : Ty s.types n) (g : Term s n Γ (.arr a z)) (v : Term s n Γ a),
      p = .app g v ∧ g.erase = f ∧ v.erase = x := by
  cases p with
  | app g v => exact ⟨_, g, v, rfl, Raw.app.inj h⟩
  | _ => contradiction

/-- The endpoints share a type and agree under *every* interpretation.
This does not require interpreting the symbol named "Eq" as equality. -/
def Agree (Γ : Ctx s n) (x y : Raw) : Prop :=
  ∃ (a : Ty s.types n) (u v : Term s n Γ a), u.erase = x ∧ v.erase = y ∧
    ∀ I η (ρ : Env I η Γ), denote I η ρ u = denote I η ρ v

private theorem Agree.symm {x y : Raw} (h : Agree Γ x y) : Agree Γ y x := by
  obtain ⟨a, u, v, hx, hy, eq⟩ := h
  exact ⟨a, v, u, hy, hx, fun I η ρ => (eq I η ρ).symm⟩

private theorem Agree.trans (types : (s.types.map TypeDecl.id).Nodup)
    (consts : (s.consts.map Decl.id).Nodup) {x y z : Raw}
    (h : Agree Γ x y) (k : Agree Γ y z) : Agree Γ x z := by
  obtain ⟨a, u, v, hx, hy, eq⟩ := h
  obtain ⟨b, v', w, hy', hz, eq'⟩ := k
  have e := hy.trans hy'.symm
  cases Congruence.same_type types consts v v' e
  cases Term.erase_injective types consts e
  exact ⟨a, u, w, hx, hz, fun I η ρ => (eq I η ρ).trans (eq' I η ρ)⟩

theorem Agree.holds {x y : Raw} (h : Agree Γ x y)
    (I : Interpretation s) (η : TyEnv n) (ρ : Env I η Γ) {P : Type} (payload : P) :
    Congruence.Holds I η ρ ⟨x, y, payload⟩ := by
  obtain ⟨a, u, v, hx, hy, eq⟩ := h
  exact ⟨a, u, v, hx, hy, eq I η ρ⟩

variable (c : AtStep s)

private theorem endpoints {k : RawTy} {x y nf : Raw} {fuel : Nat}
    (ok : c.normal (equality k x y) fuel = .ok nf) :
    ∃ l r, nf = equality k l r ∧ Agree c.vars x l ∧ Agree c.vars y r := by
  obtain ⟨p, q, hp, hq, hn⟩ := c.normal_faithful ok
  obtain ⟨b, g, v, rfl, hg, hv⟩ := app_inv p hp
  obtain ⟨a, f, u, rfl, hf, hu⟩ := app_inv g hg
  obtain ⟨u', v', e, same⟩ := arguments f hf u v fuel
  rw [hn] at e
  change q = _ at e
  refine ⟨u'.erase, v'.erase, ?_, ⟨a, u, u', hu, rfl, fun I η ρ => (same I η ρ).1⟩,
    ⟨b, v, v', hv, rfl, fun I η ρ => (same I η ρ).2⟩⟩
  rw [← hq, e, Term.erase, Term.erase, hf]
  rfl

private theorem refl_statement (d : AtStep s) {x statement : Raw} {proof : Lean.Expr}
    (ok : d.infer (.refl x) = .ok (statement, proof)) :
    ∃ t, d.typeOf x = .ok t ∧ statement = equality t x x := by
  rw [AtStep.infer] at ok
  cases ty : d.typeOf x with
  | error e => rw [ty] at ok; contradiction
  | ok t =>
    simp only [ty, bind, Except.bind] at ok
    cases tr : d.ty t with
    | error e => rw [tr] at ok; contradiction
    | ok a =>
      simp only [tr] at ok
      cases val : d.value x with
      | error e => rw [val] at ok; contradiction
      | ok v =>
        rw [val] at ok
        cases ok
        exact ⟨t, rfl, rfl⟩

/-- If the cited step is the successful reflexivity instruction and
the following conversion succeeds, the original operands agree. The
checker does not need a rule for the function being applied. -/
theorem checked_inputs (types : (s.types.map TypeDecl.id).Nodup)
    (consts : (s.consts.map Decl.id).Nodup)
    (d : AtStep s) {i : StepId} {h : Node} {x y out : Raw} {k : RawTy}
    {fuel : Nat} {proof : Lean.Expr}
    (first : d.infer (.refl x) = .ok (h.statement, h.proof))
    (cited : c.same i = .ok h)
    (last : c.infer (.convert (equality k x y) i fuel) = .ok (out, proof)) :
    d.typeOf x = .ok k ∧ out = equality k x y ∧ proof = h.proof ∧ Agree c.vars x y := by
  obtain ⟨node, nf, ref, rfl, rfl, target, source⟩ := c.convert_iff.mp last
  rw [ref] at cited
  cases cited
  obtain ⟨t, ty, e⟩ := refl_statement d first
  rw [e] at source
  obtain ⟨l, r, eq, _, yr⟩ := endpoints c target
  obtain ⟨l', r', eq', _, xr⟩ := endpoints c source
  have labels : k = t := by
    have e := eq.symm.trans eq'
    simp only [equality, Raw.app.injEq, Raw.const.injEq, List.cons.injEq] at e
    exact e.1.1.2.1
  have same := (Raw.app.inj (eq.symm.trans eq')).2
  rw [same] at yr
  exact ⟨labels.symm ▸ ty, rfl, rfl, Agree.trans types consts xr yr.symm⟩

theorem checked (types : (s.types.map TypeDecl.id).Nodup)
    (consts : (s.consts.map Decl.id).Nodup)
    (d : AtStep s) {i : StepId} {h : Node} {x y out : Raw} {k : RawTy}
    {fuel : Nat} {proof : Lean.Expr}
    (first : d.infer (.refl x) = .ok (h.statement, h.proof))
    (cited : c.same i = .ok h)
    (last : c.infer (.convert (equality k x y) i fuel) = .ok (out, proof)) :
    out = equality k x y ∧ proof = h.proof ∧ Agree c.vars x y := by
  exact (checked_inputs c types consts d first cited last).2

run_meta Alaya.Language.audit [``compile, ``checked_inputs, ``checked, ``Agree.holds, ``AtStep.beta_sound, ``AtStep.convert_sound]
#print axioms checked

end Alaya.Language.Beta
