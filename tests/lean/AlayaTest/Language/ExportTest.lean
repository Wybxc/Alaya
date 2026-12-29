import Alaya.Language.Checking.Export
import Alaya.Library.Proof

namespace AlayaTest.Language.ExportTest
open Alaya Alaya.Language Alaya.Proof

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def openClaim : Claim :=
  let a := RawTy.param 0
  let b := RawTy.param 1
  let fx := Raw.app (.var 2) (.var 1)
  {name := "example.flip", params := 2,
   context := ⟨[b, a, .arr a b], [equality b fx (.var 0)]⟩
   target := equality b (.var 0) fx}

def proof : Proof.Certificate := {steps := #[⟨0, .hyp 0⟩, ⟨0, .symm 0⟩], conclusion := 1}

-- A failed installation must neither leave a preliminary declaration
-- nor let Lean's error recovery introduce an axiom under the requested name.
open Lean in
run_meta do
  let name := `AlayaTest.Language.ExportTest.badWrapper
  let bad := Declaration.thmDecl {
    name, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
  let accepted ← try
    withOptions (fun o => Elab.async.set (debug.skipKernelTC.set o true) true) (addChecked bad)
    pure true
  catch _ => pure false
  if accepted || (← getEnv).contains name then throwError "failed theorem was published"

run_meta do
  let r ← install Catalog.standard openClaim proof "example.flip" `AlayaTest.Language.ExportTest.flipLocal
  let useRule : Claim := {
    name := "example.instantiated"
    target := quote%[Collections.lib] (∀ (f : Nat → Int) (x : Nat) (y : Int), f x = y → y = f x)
    allowed := ["example.flip"] }
  let env := { Catalog.standard with rules := [r] }
  let receipt : Proof.Certificate := {
    steps := #[⟨0, .fact "example.flip" [.con "Nat", .con "Int"]⟩]
    conclusion := 0 }
  let _ ← install env useRule receipt "example.instantiated" `AlayaTest.Language.ExportTest.flipAtInt
  -- An incompatible native rule under the same nominal ID has to fail in
  -- the kernel even if the schema itself still matches.
  let bad := {env with rules := [{r with theoremName := ``True.intro}]}
  let .error e ← Lean.withOptions (fun o => Lean.debug.skipKernelTC.set o true) do
      validate bad useRule receipt
    | throwError "mismatched native interpretation accepted"
  unless e.phase == "kernel" do throwError "wrong rejection {repr e}"
  let .error e ← validate env {useRule with allowed := []} receipt
    | throwError "unlisted rule accepted"
  unless e.phase == "step" && e.message.startsWith "permission:" do
    throwError "wrong rejection {repr e}"
  let .error e ← validate env {useRule with target := .const "True"} receipt
    | throwError "target substitution accepted"
  unless e.phase == "conclusion" do throwError "wrong rejection {repr e}"

example (A B : Type) (f : A → B) (x : A) (y : B) (h : f x = y) : y = f x :=
  flipLocal A B f x y h
example (f : Nat → Int) (x : Nat) (y : Int) (h : f x = y) : y = f x :=
  flipAtInt f x y h

end AlayaTest.Language.ExportTest
