import Svr.Verification.Assertions.Rules

/-! Apply local Alaya proofs in order inside a BI derivation. A prior
fact can be used repeatedly. The continuation still needs the same
spatial input, even when the fact was established using arithmetic. -/
namespace Svr.Verification.Assertions
open Lean Svr.Rust Svr.Semantics Svr.VC

theorem mathematicalCut {A : Type} (b : Noel.BI A) (p q : A) (φ : Prop)
    (proof : φ) (next : φ → Alaya.BI.entails b p q) :
    Alaya.BI.entails b p (@Resource.require A b φ q) := by
  letI := b
  exact Resource.guardIntro φ proof (next proof)

open scoped Noel.Logic

theorem fieldCut {A : Type} (b : Noel.BI A) (p q : A) (φ ψ : Prop)
    (proof : φ) (next : ψ → Alaya.BI.entails b p q) :
    letI := b
    Alaya.BI.entails b p (Resource.require φ (Noel.Connectives.pure ψ →ₙ q)) := by
  letI := b
  exact Resource.guardIntro φ proof (Noel.BI.pure_imp_intro next)

theorem checkedClaims {A : Type} (b : Noel.BI A) (i : Nat) (s : Values) (steps : Steps)
    (p q : A) (proof : Alaya.BI.entails b p (@Resource.atPoint A b s q steps)) :
    Alaya.BI.entails b p (localClaims b i s steps q) := by
  unfold localClaims
  exact proof

theorem through {A : Type} (b : Noel.BI A) (p q r : A)
    (first : Alaya.BI.entails b p q) (second : Alaya.BI.entails b q r) :
    Alaya.BI.entails b p r := by
  letI := b
  exact Alaya.BI.localCut (Alaya.BI.trans b _ _ _ first (Alaya.BI.whole b q))
    (Alaya.BI.trans b _ _ _ (Alaya.BI.removeRight b q) second)

theorem throughFrame {A : Type} (b : Noel.BI A) (p x q r k : A)
    (split : Alaya.BI.entails b p (Alaya.BI.sep b x r))
    (establish : Alaya.BI.entails b x q)
    (next : Alaya.BI.entails b (Alaya.BI.sep b q r) k) :
    Alaya.BI.entails b p k := by
  letI := b
  exact Alaya.BI.localCut
    (Alaya.BI.trans b _ _ _ split (Alaya.BI.mono b _ _ _ _ establish (Alaya.BI.refl b r))) next

private abbrev Facts := List (Scalar × Expr)

private def known (facts : Facts) (p : Scalar) : MetaM Expr := do
  let some h := facts.lookup p | throwError "missing prior mathematical fact"
  return h

private def premisesFor (facts : Facts) (ps : List Scalar) : MetaM Expr := do
  let mut h := mkConst ``True.intro
  for p in ps.reverse do
    h ← Meta.mkAppM ``And.intro #[← known facts p,h]
  return h

/-- The same BI solver checks a local entailment, restricted to the
explicit rules of that checkpoint. The ambient rules resume after it. -/
private abbrev Prove := List Rule → Expr → Expr → MetaM Expr

private def cuts (t : Task) (c : Context) (s q : Expr) (prove : Prove) (next : Expr → MetaM Answer) :
    Steps → Expr → Expr → Facts → MetaM Answer
  | [], p, _, _ => next p
  | step :: more, p, rules, facts => do
    let tail := c.law ``Resource.atPoint #[s,q,toExpr more]
    let continueWith (goal : Scalar) (proof rest : Expr) := do
      let φ := mkIntEq (math (vals s) goal) (mkIntLit 1)
      let result ← abstractOver `localFact φ fun h =>
        cuts t c s q prove next more p rest ((goal,h) :: facts)
      return {result with proof := c.law ``mathematicalCut #[p,tail,φ,proof,result.proof]}
    let field (src dst : Svr.Spec.SpatialFormula) (viaRule : Bool) := do
      let φ := formula (vals s) src
      let ψ := formula (vals s) dst
      let some h ← arithmetic φ | throwError "unproved field assertion {φ}"
      let (guard,proof,tailRules) ← if viaRule then do
          let rule := mkProj ``And 0 rules
          let guard := mkAnd (← Meta.inferType rule) φ
          pure (guard,← Meta.mkAppM ``And.intro #[rule,h],mkProj ``And 1 rules)
        else pure (φ,h,rules)
      let rest ← abstractOver `localField ψ fun _ =>
        cuts t c s q prove next more p tailRules facts
      return {rest with proof := c.law ``fieldCut #[p,tail,guard,ψ,proof,rest.proof]}
    match step with
    | .spatial view => field view.formula view.formula false
    | .via view goal _ => field view.formula goal true
    | .checkpoint f names =>
      let args ← c.arguments t.sig (vals s) f
      let claim ← predicate t.lib c f args
      let uses ← instantiate t c args names
      let input := (uses.head?.map (·.input)).getD (c.footprint claim)
      if !(← Meta.isDefEq p input) then
        if let some part ← c.select p input then
          let h ← prove uses input claim
          let rest ← cuts t c s q prove next more (c.sep claim part.frame) rules facts
          let proof := c.law ``throughFrame #[p,input,claim,part.frame,tail,part.proof,h,rest.proof]
          return {rest with proof}
      let h ← prove uses p claim
      let rest ← cuts t c s q prove next more claim rules facts
      return {rest with proof := c.law ``through #[p,claim,tail,h,rest.proof]}
    | .proved goal hs .. =>
      let theoremAt := mkApp (mkProj ``And 0 rules) s
      let proof := mkApp5 (mkConst ``VC.applyGiven) s (toExpr goal) (toExpr hs)
        theoremAt (← premisesFor facts hs)
      continueWith goal proof (mkProj ``And 1 rules)
    | .math .auto (some goal) =>
      let φ := mkIntEq (math (vals s) goal) (mkIntLit 1)
      let some h ← arithmetic φ | throwError "unproved local assertion {φ}"
      continueWith goal h rules
    | .math (.exact prior) (some goal) => continueWith goal (← known facts prior) rules
    | .math .auto none => cuts t c s q prove next more p rules facts
    | _ => throwError "expected a mathematical assertion or predicate checkpoint"

def inlineAt (t : Task) (c : Context) (p marker : Expr)
    (prove : Prove) (next : Expr → MetaM Answer) :
    MetaM Answer := do
  let args := marker.getAppArgs
  let some i := args[2]!.nat? | throwError "invalid local proof"
  let some row := t.graph.rows[i]? | throwError "missing proof row"
  let some evidence := t.graph.markers.lookup i | throwError "missing local theorem"
  let (s,q) := (args[3]!,args[5]!)
  let proof ← try
    cuts t c s q prove next row.info.marks.steps p evidence []
  catch ex =>
    throwError "proof! at {row.site.control.pc}\n{ex.toMessageData}"
  return {proof with proof := c.law ``checkedClaims #[args[2]!,s,args[4]!,p,q,proof.proof]}

end Svr.Verification.Assertions
