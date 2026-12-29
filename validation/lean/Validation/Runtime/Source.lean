import Validation.Runtime.Owned
import Alaya.Language.Audit

/-! Translation validation by printing the *interpreted* syntax tree. The
surface is deliberately canonical. Every byte of the module, including the
type declaration, comes from the grammar or its fixed prelude. -/
namespace Svr.Owned

def Local.rust : Local → String
  | .arg => "e"
  | .lhs => "x"
  | .rhs => "y"

def Place.rust : Place → String
  | .local name => name.rust
  | .unbox name => "*" ++ name.rust

def Value.rust : Value → String
  | .move p => p.rust
  | .call p => "simplify(" ++ p.rust ++ ")"
  | .zero => "Const(0)"

def Body.rust (indent : String) : Body → String
  | .ret v => v.rust
  | .node op l r =>
    (match op with | .add => "Add" | .mul => "Mul") ++
      "(Box::new(" ++ l.rust ++ "), Box::new(" ++ r.rust ++ "))"
  | .bind name v rest =>
    let more := indent ++ "    "
    "{\n" ++ more ++ "let " ++ name.rust ++ " = " ++ v.rust ++ ";\n" ++
      more ++ rest.rust more ++ "\n" ++ indent ++ "}"
  | .matchZero v yes name other =>
    let more := indent ++ "    "
    "match " ++ v.rust ++ " {\n" ++ more ++ "Const(0) => " ++ yes.rust more ++
      ",\n" ++ more ++ name.rust ++ " => " ++ other.rust more ++ ",\n" ++ indent ++ "}"

def Body.arm (pat : String) (body : Body) :=
  "        " ++ pat ++ " => " ++ body.rust "        " ++
    (match body with | .bind .. | .matchZero .. => "\n" | _ => ",\n")

def render (p : Program) : String :=
  "// Adapted from Alaya validation/producers/strategies/src/simplifier.rs, Apache-2.0. See LICENSE.\n" ++
  "// The runtime module is compiled without the proof producer.\n" ++
  "#[derive(Clone, Debug, PartialEq, Eq)]\npub enum Expr {\n" ++
  "    Const(i64),\n    Var(usize),\n    Add(Box<Expr>, Box<Expr>),\n" ++
  "    Mul(Box<Expr>, Box<Expr>),\n}\n\n" ++
  "pub fn simplify(e: Expr) -> Expr {\n    use Expr::*;\n    match e {\n" ++
  p.atom.arm "Const(_) | Var(_)" ++ p.add.arm "Add(x, y)" ++ p.mul.arm "Mul(x, y)" ++
  "    }\n}\n"

/-- Only typed syntax enters the interpreter. Even a malicious extraction
result still has to print exactly the verifier-owned source. -/
def simplify : Program := by_elab
  let .ok json := Lean.Json.parse (include_str "../../../fixtures/runtime/owned.json")
    | throwError "malformed program JSON"
  let .ok p := Lean.fromJson? (α := Program) json
    | throwError "invalid owned Rust program"
  return Lean.toExpr p

def crateRoot : String := include_str "../../../../examples/expressions/src/lib.rs"

theorem root_linked : crateRoot = "#![forbid(unsafe_code)]\npub mod simplifier;\n\n#[cfg(feature = \"spec\")]\npub mod model;\n" := by
  decide +kernel

def source : String := include_str "../../../../examples/expressions/src/simplifier.rs"

theorem linked : render simplify = source := by decide +kernel

def dropLeft : Program :=
  { simplify with
    add := .bind .lhs (.call (.unbox .lhs))
      (.matchZero (.call (.unbox .rhs)) (.ret .zero) .rhs
        (.node .add (.move (.local .lhs)) (.move (.local .rhs)))) }

theorem bad_source : render dropLeft ≠ source := by decide +kernel

open Validation.Math.Expressions in
theorem counterexample :
    Runs dropLeft (.add (.var 0) (.const 0)) (.const 0) ∧
    (Expr.add (.var 0) (.const 0)).eval (fun _ => 1) ≠ (Expr.const 0).eval (fun _ => 1) :=
  ⟨⟨2, rfl⟩, by decide⟩

run_meta Alaya.Language.audit [``root_linked, ``linked, ``bad_source, ``counterexample]

end Svr.Owned
