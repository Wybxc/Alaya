import Svr.Validation.Runtime.Source

/-! A second user of the owned expression semantics. Its read-only
environment carries the slot and a shared expression. Only a clone may
transfer that expression to the owned result. -/
namespace Svr.Substitution
open Owned

inductive Test where
  | eq | ne
  deriving Repr, Lean.FromJson, Lean.ToExpr

inductive Action where
  | input | copy
  deriving Repr, Lean.FromJson, Lean.ToExpr

structure Node where
  op : Bin
  left : Place
  right : Place
  deriving Repr, Lean.FromJson, Lean.ToExpr

structure Program where
  test : Test
  hit : Action
  miss : Action
  add : Node
  mul : Node
  deriving Repr, Lean.FromJson, Lean.ToExpr

def code : Program := by_elab
  let .ok j := Lean.Json.parse (include_str "../../../validation/fixtures/transform/substitution.json")
    | throwError "invalid transformation fixture"
  let .ok p := Lean.fromJson? (α := Program) j
    | throwError "unsupported transformation program"
  return Lean.toExpr p

def Action.rust : Action → String
  | .input => "e"
  | .copy => "value.clone()"

def Test.rust : Test → String
  | .eq => "=="
  | .ne => "!="

def Node.body (n : Node) : Body := .node n.op (.call n.left) (.call n.right)

def Node.render (n : Node) (arm : String) : String :=
  let f := match n.op with | .add => "Add" | .mul => "Mul"
  let recCall := fun (p : Place) =>
    "            Box::new(substitute(" ++ p.rust ++ ", slot, value)),\n"
  "        " ++ arm ++ "(x, y) => " ++ f ++ "(\n" ++
    recCall n.left ++ recCall n.right ++ "        ),\n"

def render (p : Program) : String :=
  "#![forbid(unsafe_code)]\n\nuse expressions::simplifier::Expr;\n\n" ++
  "pub fn substitute(e: Expr, slot: usize, value: &Expr) -> Expr {\n" ++
  "    use Expr::*;\n    match e {\n" ++
  "        Var(i) if i " ++ p.test.rust ++ " slot => " ++ p.hit.rust ++ ",\n" ++
  "        Const(_) | Var(_) => " ++ p.miss.rust ++ ",\n" ++
  p.add.render "Add" ++ p.mul.render "Mul" ++ "    }\n}\n"

def source := include_str "../../../examples/substitution/src/lib.rs"

theorem linked : render code = source := by decide +kernel

theorem swapped : render {code with test := .ne} ≠ source := by decide +kernel

run_meta Alaya.Language.audit [``linked, ``swapped]

end Svr.Substitution
