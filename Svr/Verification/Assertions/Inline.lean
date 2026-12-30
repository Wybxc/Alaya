import Svr.Verification.Assertions.Rules

/-! Apply ordinary local Alaya proofs inside a BI derivation. A prior
fact can be used repeatedly. The continuation still needs the same
spatial input, even when the fact was established using arithmetic. -/
namespace Svr.Verification.Assertions
open Lean Svr.Rust Svr.Semantics Svr.VC

theorem mathematicalCut {A : Type} (b : Noel.BI A) (p q : A) (φ : Prop)
    (proof : φ) (next : φ → Alaya.BI.entails b p q) :
    Alaya.BI.entails b p (@Resource.require A b φ q) := by
  letI := b
  exact Resource.guardIntro φ proof (next proof)

theorem checkedClaims {A : Type} (b : Noel.BI A) (i : Nat) (s : Values) (steps : Steps)
    (p q : A) (proof : Alaya.BI.entails b p (@Resource.atPoint A b s q steps)) :
    Alaya.BI.entails b p (localClaims b i s steps q) := by
  unfold localClaims
  exact proof

private abbrev Facts := List (Scalar × Expr)

private def known (facts : Facts) (p : Scalar) : MetaM Expr := do
  let some h := facts.lookup p | throwError "missing prior mathematical fact"
  return h

private def premisesFor (facts : Facts) (ps : List Scalar) : MetaM Expr := do
  let mut h := mkConst ``True.intro
  for p in ps.reverse do
    h ← Meta.mkAppM ``And.intro #[← known facts p,h]
  return h

private def cuts (c : Context) (s p q : Expr) (next : MetaM Answer) :
    Steps → Expr → Facts → MetaM Answer
  | [], _, _ => next
  | step :: more, rules, facts => do
    let continueWith (goal : Scalar) (proof rest : Expr) := do
      let φ := mkIntEq (math (vals s) goal) (mkIntLit 1)
      let tail := c.law ``Resource.atPoint #[s,q,toExpr more]
      let result ← abstractOver `localFact φ fun h =>
        cuts c s p q next more rest ((goal,h) :: facts)
      return {result with proof := c.law ``mathematicalCut #[p,tail,φ,proof,result.proof]}
    match step with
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
    | .math .auto none => cuts c s p q next more rules facts
    | _ => throwError "expected a mathematical cut"

def inlineAt (t : Task) (c : Context) (p marker : Expr) (next : MetaM Answer) :
    MetaM Answer := do
  let args := marker.getAppArgs
  let some i := args[2]!.nat? | throwError "invalid local proof"
  let some row := t.graph.rows[i]? | throwError "missing proof row"
  let some evidence := t.graph.markers.lookup i | throwError "missing local theorem"
  let (s,q) := (args[3]!,args[5]!)
  let proof ← try
    cuts c s p q next row.info.marks.steps evidence []
  catch ex =>
    throwError "proof! at {row.site.control.pc}\n{ex.toMessageData}"
  return {proof with proof := c.law ``checkedClaims #[args[2]!,s,args[4]!,p,q,proof.proof]}

end Svr.Verification.Assertions
