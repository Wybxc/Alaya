import Laws.Math.Expressions
import Alaya.Protocol.Proof
import Lean

/-! Import a saved certificate using an independent statement in Lean.
No Rust process, serialized claim, or expected search trace is required. -/
namespace AlayaTest.ModelReplay
open Alaya Alaya.Proof Laws.Math.Expressions

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private def problem : Claim := {
  name := "checked_simplifier"
  allowed := ["Expr.induction", "Expr.simplify_const", "Expr.simplify_var",
    "Expr.simplify_add", "Expr.eval_smartAdd", "Expr.eval_add",
    "Expr.simplify_mul", "Expr.eval_mul"]
  target := quote%[lib] (∀ (e : Expr) (ρ : Nat → Int), (e.simplify).eval ρ = e.eval ρ)
}

run_meta do
  let .ok data := Lean.Json.parse (include_str "../../fixtures/model/simplify-sound.proof.json")
    | throwError "malformed proof JSON"
  let .ok cert := Protocol.decodeCertificate data | throwError "malformed certificate"
  match ← validateAndStage environment problem cert `AlayaTest.ModelReplay.checked with
  | .error e => throwError "{repr e}"
  | .ok (_, ready) => Lean.setEnv ready

theorem simplify_sound (e : Expr) (ρ : Nat → Int) : (e.simplify).eval ρ = e.eval ρ :=
  checked Fin.elim0 e ρ

example (e : Expr) (ρ : Nat → Int) : e.simplify.simplify.eval ρ = e.eval ρ :=
  (simplify_sound _ ρ).trans (simplify_sound e ρ)

-- Later requests may opt in to the newly proved rule. The original
-- environment deliberately lacked that rule when checking the saved proof.
private def extended : Proof.Environment :=
  {environment with rules := (rule%[lib] "Expr.simplify_sound" simplify_sound) :: environment.rules}

private def twice : Claim := {
  name := "twice", allowed := ["Expr.simplify_sound"]
  target := quote%[lib] (∀ (e : Expr) (ρ : Nat → Int), e.simplify.simplify.eval ρ = e.eval ρ)
}

run_meta do
  let a := RawTy.con "Expr"
  let env := RawTy.arr (.con "Nat") (.con "Int")
  let e := Raw.var 1
  let ρ := Raw.var 0
  let cert : Proof.Certificate := {
    scopes := #[⟨0, .variableOf a⟩, ⟨1, .variableOf env⟩]
    steps := #[⟨2, .fact "Expr.simplify_sound"⟩,
      ⟨2, .specialize 0 [.app (.const "Expr.simplify") e, ρ]⟩,
      ⟨2, .specialize 0 [e, ρ]⟩, ⟨2, .trans 1 2⟩, ⟨1, .intro 3⟩, ⟨0, .intro 4⟩]
    conclusion := 5
  }
  let .error err ← validate environment twice cert | throwError "premature rule access"
  unless err.phase == "catalog" do throwError "{repr err}"
  let .ok _ ← validate extended twice cert | throwError "failed to reuse checked theorem"

-- A claimed replacement of x + 0 by zero fails for a concrete environment.
example : ¬ ∀ ρ : Nat → Int, (Expr.add (.var 0) (.const 0)).eval ρ = (Expr.const 0).eval ρ := by
  intro h
  exact (by decide : (1 : Int) ≠ 0) (h fun _ => 1)

-- Equivalence alone cannot certify that the claimed output was produced.
example (x : Nat) :
    let e := Expr.add (.var x) (.const 0)
    let other := Expr.add (.const 0) (.var x)
    (∀ ρ, e.eval ρ = other.eval ρ) ∧ e.simplify ≠ other := by
  constructor
  · exact fun ρ => (Int.add_zero (ρ x)).trans (Int.zero_add (ρ x)).symm
  · change Expr.var x ≠ .add (.const 0) (.var x)
    exact fun h => nomatch h

end AlayaTest.ModelReplay
