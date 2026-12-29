import Alaya.Language.Linking.Interface
import Svr.Spec.Contract

/-! Verifier-side ABI for the bounds library. This module does not import a
Rust implementation or an implementation theorem. -/
namespace Svr.Limits
open Alaya Alaya.Proof Alaya.Language Lean

inductive Revision where
  | bounds
  | exact
  deriving BEq, Repr, DecidableEq, ToExpr

def cap (a b top : Int) := Int.le a top ∧ Int.le b top

def guarantee : Revision → Int → Int → Int → Prop
  | .bounds => cap
  | .exact => fun a b z => (z = a ∨ z = b) ∧ cap a b z

def contract (v : Revision) : Svr.Spec.Contract (Int × Int) Int :=
  ⟨fun _ => True, fun (a,b) => guarantee v a b⟩

theorem stronger (a b r : Int) (h : guarantee .exact a b r) : guarantee .bounds a b r := h.2

theorem strict_change :
    guarantee .bounds 1 2 3 ∧ ¬ guarantee .exact 1 2 3 := by
  simp [guarantee, cap]
  change (1 : Int) ≤ 3 ∧ 2 ≤ (3 : Int)
  decide

def promised (v : Revision) : Prop := ∀ a b, ∃ z, guarantee v a b z

def capDecl : SpecFn :=
  let le := fun x => binary "Int.le" x (.var 0)
  { id := "limits.cap", args := List.replicate 3 (.con "Int"), result := .prop,
    body := binary "And" (le (.var 2)) (le (.var 1)) }

def output (v : Revision) : Raw :=
  match v with
  | .bounds => capDecl.body
  | .exact =>
    let eq := fun x => equality (.con "Int") (.var 0) x
    binary "And" (binary "Or" (eq (.var 2)) (eq (.var 1))) capDecl.body

def maximum (v : Revision) : Law := {
  id := "limits::maximum"
  args := [("a", .con "Int"), ("b", .con "Int")]
  result := some (.con "Int")
  ensures := output v }

def through : Law := {
  id := "limits::through"
  args := ["a","b","mid","top"].map fun id => (id, .con "Int")
  requires := [("am", binary "Int.le" (.var 3) (.var 1)),
    ("bm", binary "Int.le" (.var 2) (.var 1)), ("mt", binary "Int.le" (.var 1) (.var 0))]
  ensures := [Raw.var 3, .var 2, .var 0].foldl Raw.app (.const "limits.cap") }

def profile : Basis :=
  {Standard.profile with defaults := ["Int.le_refl", "Or.left", "Or.right"]}

def revision (h : Interface) : Except String Revision := do
  unless h.moduleId == "limits" do
    throw "link: incompatible interpretation"
  h.validate profile
  let [decl] := h.definitions | throw "link: expected one public predicate"
  unless decl.transparency == .transparent do throw "link: incompatible transparency"
  unless decl == capDecl do throw "link: predicate interpretation differs"
  unless h.strategies == ["limits::enclose"] do throw "link: incompatible strategy registry"
  if h.laws == [maximum .bounds, through] then return .bounds
  if h.laws == [maximum .exact, through] then return .exact
  throw "link: unsupported maximum contract"

/-- Execution authority is supplied by the verifier for the actual Rust
callee. An imported logical fact cannot opt into this table. -/
def runtimeLaws (v : Revision) : List Law := [maximum v]

def producer (h : Interface) : Input := {basis := profile, definitions := h.definitions}
def exported : Name := `LimitExports.Checked
def consumer (h : Interface) := h.client profile exported

def input (data : String) : Except String Interface := do
  let h ← Interface.decode data
  let _ ← revision h
  return h

def checkedExports (api program proof : String) : MetaM Json := do
  let .ok h := input api | throwError "link: invalid current interface"
  let .ok book := (Json.parse program).bind Codec.book | throwError "link: invalid book"
  if let .error e := h.matchesBook book then throwError "{e}"
  let result ← fromWire (producer h) program proof exported
  return result.report

run_meta Alaya.Language.audit [``stronger, ``strict_change]

end Svr.Limits
