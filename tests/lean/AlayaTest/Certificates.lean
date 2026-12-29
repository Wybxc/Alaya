import Alaya.Protocol.Proof
import Alaya.Evidence
import Alaya.Library.Proof
import Lean

namespace AlayaTest.Certificates
open Alaya Alaya.Proof

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private def imp := binary "Imp"
private def p := Raw.var 2
private def q := Raw.var 1
private def r := Raw.var 0
private def n := RawTy.con "Nat"
private def top := Raw.const "True"

private def identityClaim : Claim :=
  {name := "identity", target := all .prop (imp r r)}

private def identityProof : Certificate :=
  ⟨#[⟨0, .variableOf .prop⟩, ⟨1, .assumption r⟩],
   #[⟨2, .hyp 0⟩, ⟨1, .intro 0⟩, ⟨0, .intro 1⟩], 2⟩

private def composeClaim : Claim :=
  {name := "compose", context := ⟨[.prop, .prop, .prop], []⟩
   target := imp (imp p q) (imp (imp q r) (imp p r))}

private def composeProof : Certificate :=
  ⟨#[⟨0, .assumption (imp p q)⟩, ⟨1, .assumption (imp q r)⟩, ⟨2, .assumption p⟩],
   #[⟨3, .hyp 2⟩, ⟨3, .hyp 1⟩, ⟨3, .hyp 0⟩, ⟨3, .apply 0 2⟩, ⟨3, .apply 1 3⟩,
     ⟨2, .intro 4⟩, ⟨1, .intro 5⟩, ⟨0, .intro 6⟩], 7⟩

private def congrClaim : Claim :=
  {name := "congruence", context := ⟨[.arr n n, n, n], []⟩
   target := imp (equality n p q) (equality n (.app r p) (.app r q))}

private def congrProof : Certificate :=
  ⟨#[⟨0, .assumption (equality n p q)⟩],
   #[⟨1, .hyp 0⟩, ⟨1, .refl r⟩, ⟨1, .congr 1 0⟩, ⟨0, .intro 2⟩], 3⟩

private def existential : Raw := .app (.const "Exists" [n]) (.lam n top)

private def check (claim : Claim) (cert : Certificate) (env := Catalog.standard) :
    Lean.MetaM Unit := do
  let .ok q := Protocol.decodeClaim (Protocol.encodeClaim claim)
    | throwError "claim round trip failed"
  let .ok p := Protocol.decodeCertificate (Protocol.encodeCertificate cert)
    | throwError "certificate round trip failed"
  let .ok rebuilt := Alaya.Evidence.elaborate (Alaya.Evidence.quoteProof p)
    | throwError "could not name the steps of {claim.name}"
  unless Protocol.encodeCertificate rebuilt == Protocol.encodeCertificate p do
    throwError "changed a step, scope or reference in {claim.name}"
  match ← validate env q rebuilt with
  | .ok _ => pure ()
  | .error e => throwError "{claim.name}: {repr e}"

private def reject (claim : Claim) (cert : Certificate) (phase : String) (idx : Option Nat)
    (env := Catalog.standard) : Lean.MetaM Unit := do
  match ← validate env claim cert with
  | .ok _ => throwError "accepted a bad certificate for {claim.name}"
  | .error e =>
    unless e.phase == phase && e.step == idx do
      throwError "rejected {claim.name} at the wrong step: {repr e}"

run_meta do
  -- Every exported schema must actually bind the specified Lean theorem.
  for rule in Catalog.standard.rules do
    let goal : Claim := {
      name := rule.id, allowed := [rule.id], params := rule.params, target := rule.statement }
    let args := (List.range rule.params).map RawTy.param
    check goal ⟨#[], #[⟨0, .fact rule.id args⟩], 0⟩
  check identityClaim identityProof
  let applied := Raw.app (.lam .prop (.var 0)) top
  let logic : Claim := {name := "transport", target := top, allowed := ["True.intro"]}
  check logic ⟨#[], #[⟨0, .refl top⟩, ⟨0, .fact "True.intro"⟩, ⟨0, .transport 0 1⟩], 2⟩
  check {logic with target := applied}
    ⟨#[], #[⟨0, .fact "True.intro"⟩, ⟨0, .convert applied 0 1⟩], 1⟩
  let redex : Claim := {name := "redex", context := ⟨[], [applied]⟩, target := top}
  check redex ⟨#[], #[⟨0, .hyp 0⟩, ⟨0, .beta 0 1⟩], 1⟩
  reject redex ⟨#[], #[⟨0, .hyp 0⟩, ⟨0, .beta 0 0⟩], 1⟩ "step" (some 1)
  reject redex ⟨#[], #[⟨0, .hyp 0⟩, ⟨0, .convert top 0 0⟩], 1⟩ "step" (some 1)
  reject logic ⟨#[], #[⟨0, .refl top⟩, ⟨0, .transport 0 0⟩], 1⟩ "step" (some 1)
  reject logic ⟨#[], #[⟨0, .refl top⟩, ⟨0, .convert top 0 100⟩], 1⟩ "step" (some 1)
  reject logic ⟨#[], #[⟨0, .fact "True.intro"⟩, ⟨0, .convert applied 0 0⟩], 1⟩ "step" (some 1)
  check composeClaim composeProof
  check congrClaim congrProof
  check {name := "shared", context := ⟨[.prop], [r]⟩, target := r}
    ⟨#[], #[⟨0, .hyp 0⟩, ⟨0, .pair 0 0⟩, ⟨0, .first 1⟩, ⟨0, .second 1⟩], 3⟩
  check {name := "weakening", context := ⟨[.prop], [r]⟩, target := all n q}
    ⟨#[⟨0, .variableOf n⟩], #[⟨0, .hyp 0⟩, ⟨1, .weaken 0⟩, ⟨0, .intro 1⟩], 2⟩
  check {name := "eliminate", context := ⟨[], [existential]⟩, target := top}
    ⟨#[⟨0, .variableOf n⟩, ⟨1, .assumption top⟩],
     #[⟨0, .hyp 0⟩, ⟨2, .hyp 0⟩, ⟨1, .intro 1⟩, ⟨0, .intro 2⟩, ⟨0, .casesExists 0 3 top⟩], 4⟩
  check {name := "ext", target := equality (.arr n n) (.lam n r) (.lam n r)}
    ⟨#[⟨0, .variableOf n⟩], #[⟨1, .refl r⟩, ⟨0, .funext 0⟩], 1⟩
  reject identityClaim ⟨#[], #[⟨0, .hyp 0⟩], 0⟩ "step" (some 0)
  reject identityClaim ⟨#[], #[⟨0, .symm 0⟩], 0⟩ "step" (some 0)
  reject identityClaim ⟨#[], #[⟨0, .intro 1⟩, ⟨0, .intro 0⟩], 1⟩ "step" (some 0)
  reject identityClaim {identityProof with conclusion := 0} "conclusion" (some 0)
  reject {identityClaim with target := top} identityProof "conclusion" (some 2)
  reject identityClaim ⟨#[⟨1, .variableOf n⟩], #[], 0⟩ "scope" none
  reject identityClaim ⟨#[⟨0, .assumption top⟩], #[⟨1, .hyp 0⟩, ⟨0, .pair 0 0⟩], 1⟩
    "step" (some 1)
  reject identityClaim ⟨#[], #[⟨0, .fact "True.intro" []⟩], 0⟩ "step" (some 0)
  reject {identityClaim with allowed := ["List.append_assoc"]}
    ⟨#[], #[⟨0, .fact "List.append_assoc" []⟩], 0⟩ "step" (some 0)

/-- A separate mathematical library and theorem. No standard prelude required. -/
inductive Token : Prop where
  | present

def tokenLib : Library TypeInterp.empty :=
  ⟨[⟨⟨"token", "token", "AlayaTest.Certificates.Token", 0, .prop⟩, fun _ => Token⟩]⟩

def external : Environment :=
  ⟨[], TypeInterp.empty, tokenLib, ``tokenLib,
    [⟨"present", 0, .const "token", ``Token.present⟩]⟩

run_meta do
  let claim : Claim := {name := "external", allowed := ["present"], target := .const "token"}
  let cert : Certificate := ⟨#[], #[⟨0, .fact "present" []⟩], 0⟩
  check claim cert external
  -- A false native association passes syntax checks but fails the final kernel check.
  reject claim cert "kernel" (some 0)
    {external with rules := [⟨"present", 0, .const "token", ``True.intro⟩]}

end AlayaTest.Certificates
