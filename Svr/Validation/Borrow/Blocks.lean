import Svr.Validation.Borrow.Scope

/-! A narrow source grammar for integer-valued Rust blocks with lexical
reborrows. The renderer and interpreter consume the same syntax. A local
can hold a copy of an i32 or a name. There is no expression for a final
value or an assertion about a resource. -/
namespace Svr.Borrow.Blocks
open Svr.Validation.Resource Commands

inductive Local where
  | integer (z : Int)
  | reference (γ : Name)

abbrev Env := List (String × Local)

def lookup (e : Env) (x : String) : Option Local :=
  (e.find? (fun pair => pair.1 == x)).map Prod.snd

private def invalid {A : Type} : Effect A :=
  Effect.primitive (fun _ => .error .unauthorized) (by intros; contradiction)

private def withRef {A : Type} (e : Env) (x : String) (k : Name → Effect A) : Effect A :=
  match lookup e x with
  | some (.reference γ) => k γ
  | _ => invalid

inductive Expr where
  | var (id : String)
  | deref (id : String)

def Expr.render : Expr → String
  | .var id => id
  | .deref id => "*" ++ id

def Expr.eval (e : Env) : Expr → Effect Int
  | .var id =>
    match lookup e id with
    | some (.integer z) => Effect.pure z
    | _ => invalid
  | .deref id => withRef e id load

inductive Test where
  | lt | le

def Test.render : Test → String
  | .lt => " < "
  | .le => " <= "

def Test.split (op : Test) (x y : Int) (yes no : Effect Unit) : Effect Unit :=
  match op with
  | .lt => Effect.branch (x < y) yes no
  | .le => Effect.branch (x ≤ y) yes no

inductive Stmt where
  | add (id : String) (n : Nat)
  | guard (x : Expr) (op : Test) (y : Expr) (body : Stmt)
  | seq (first second : Stmt)

def Stmt.render (indent : String) : Stmt → String
  | .add id n => indent ++ "*" ++ id ++ " += " ++ toString n ++ ";\n"
  | .guard x op y body =>
    indent ++ "if " ++ x.render ++ op.render ++ y.render ++ " {\n" ++
    body.render (indent ++ "    ") ++ indent ++ "}\n"
  | .seq a b => a.render indent ++ b.render indent

def Stmt.eval (e : Env) : Stmt → Effect Unit
  | .add id n =>
    if n ≤ 2147483647 then withRef e id fun γ =>
      (load γ).bind fun z => perform γ (.write (z + n))
    else invalid
  | .guard x op y body =>
    (x.eval e).bind fun a => (y.eval e).bind fun b =>
      op.split a b (body.eval e) (Effect.pure ())
  | .seq a b => (a.eval e).bind fun _ => b.eval e

inductive Block where
  | result (x : Expr)
  | statement (a : Stmt) (rest : Block)
  | scope (value inner outer : String) (nested rest : Block)

def Block.render (indent : String) : Block → String
  | .result x => indent ++ x.render ++ "\n"
  | .statement a b => a.render indent ++ b.render indent
  | .scope value inner outer nested rest =>
    let more := indent ++ "    "
    indent ++ "let " ++ value ++ " = {\n" ++
    more ++ "let " ++ inner ++ " = &mut *" ++ outer ++ ";\n" ++
    nested.render more ++ indent ++ "};\n" ++ rest.render indent

def Block.eval (e : Env) : Block → Effect Int
  | .result x => x.eval e
  | .statement a rest => (a.eval e).bind fun _ => rest.eval e
  | .scope value inner outer nested rest =>
    withRef e outer fun γ =>
      (scopedLoan γ fun δ => nested.eval ((inner, .reference δ) :: e)).bind fun v =>
        rest.eval ((value, .integer v) :: e)

def render (body : Block) : String :=
  "use crate::larger_mut;\n\n" ++
  "/// Increment a maximal field twice, stopping at the limit.\n" ++
  "/// Return its value after the first opportunity to increment.\n" ++
  "pub fn bump_twice(p: &mut (i32, i32), limit: i32) -> i32 {\n" ++
  "    let primary = larger_mut(p);\n" ++ body.render "    " ++ "}\n"

def environment (k : Region) (limit : Int) : Env :=
  [("primary", .reference (.field k 0)), ("limit", .integer limit)]

def execute {run : Provider} (h : Borrow.Provides run larger) (l : Layout) (k : Region)
    (p : Pair) (limit : Int) (body : Block) : Effect Int :=
  (select h l k p).bind fun _ =>
  (body.eval (environment k limit)).bind fun z =>
  (perform (.field k 0) .release).bind fun _ =>
  Effect.pure z

/-- Executable projection independent of any provider proof. It runs
even for an incorrect selector or a block with a dangling local. -/
def evaluate (run : Provider) (l : Layout) (k : Region) (p : Pair) (limit : Int)
    (body : Block) : Except Fault (Int × State) := do
  let borrowed ← run l (init k p)
  let (v, t) ← (body.eval (environment k limit)).run borrowed
  let done ← step t (.field k 0) .release
  return (v, done)

theorem projection {run : Provider} (h : Borrow.Provides run larger) (l : Layout)
    (k : Region) (p : Pair) (limit : Int) (body : Block) :
    (execute h l k p limit body).run (init k p) = evaluate run l k p limit body := by
  simp only [execute, evaluate, select, Effect.call, Effect.bind, selectRun, run_perform,
    Effect.pure, Except.map, Bind.bind, Except.bind]
  cases run l (init k p) with
  | error => rfl
  | ok s =>
    dsimp only
    cases (body.eval (environment k limit)).run s with
    | error => rfl
    | ok pair =>
      obtain ⟨v,t⟩ := pair
      dsimp only
      cases step t (.field k 0) .release <;> rfl

theorem no_out_of_scope (e : Env) (x : String) (absent : lookup e x = none) (s : State) :
    (Expr.eval e (.deref x)).run s = .error .unauthorized := by
  rw [Expr.eval, withRef, absent]
  rfl

end Svr.Borrow.Blocks
