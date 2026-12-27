import Alaya.Language.Surface.Arguments

/-! Canonical spelling of one proof operation. The reader builds named
evidence with a head and a list of subproofs. It has no constructor
that can inject a derivation into the evidence. -/
namespace Alaya.Evidence.Surface
open Alaya Alaya.Proof Alaya.Evidence

abbrev Operation := Head × List String

def unary (op : Token) (i : Nat) : Tokens :=
  [op, proofId i, key ")"]

def binaryOp (op : Token) (i j : Nat) : Tokens :=
  [op, proofId i, key ",", proofId j, key ")"]

def operation (v : Vars) : Inference → Tokens
  | .fact id [] => [key "rule(", .literal id, key ")"]
  | .fact id (a::as) => key "rule::<" :: printTy a ++ typeArgs as ++ [.literal id, key ")"]
  | .hyp i => [key "premise(", number i, key ")"]
  | .weaken i => unary (key "weaken(") i
  | .intro i => unary (key "intro(") i
  | .specialize i xs => key "specialize(" :: proofId i :: valueArgs v xs
  | .apply i j => binaryOp (key "modus_ponens(") i j
  | .pair i j => binaryOp (key "And::intro(") i j
  | .first i => unary (key "And::left(") i
  | .second i => unary (key "And::right(") i
  | .witness p x i =>
    key "Exists::intro(" :: term v 0 p ++ key "," :: term v 0 x ++ [key ",", proofId i, key ")"]
  | .casesExists i j p =>
    [key "Exists::elim(", proofId i, key ",", proofId j, key ","] ++ term v 0 p ++ [key ")"]
  | .refl x => key "Eq::refl(" :: term v 0 x ++ [key ")"]
  | .symm i => unary (key "Eq::symm(") i
  | .trans i j => binaryOp (key "Eq::trans(") i j
  | .congr i j => binaryOp (key "Eq::congr(") i j
  | .funext i => unary (key "funext(") i
  | .rewrite i dir loc x y =>
    [key "rewrite(", proofId i, key ",", direction dir, key ","] ++ path loc ++
    key "," :: term v 0 x ++ key "," :: term v 0 y ++ [key ")"]
  | .transport i j => binaryOp (key "transport(") i j
  | .convert p i n =>
    key "change(" :: term v 0 p ++ [key ",", proofId i, key ",", number n, key ")"]
  | .beta i n => [key "normalize(", proofId i, key ",", number n, key ")"]
  | .unfold id p i =>
    [key "unfold(", .literal id, key ","] ++ term v 0 p ++ [key ",", proofId i, key ")"]

def one (h : Head) : Reader Operation := do
  let p ← readProofId
  expect (key ")")
  return (h,[p])

def two (h : Head) : Reader Operation := do
  let a ← readProofId
  expect (key ",")
  let b ← readProofId
  expect (key ")")
  return (h,[a,b])

def readOperation (v : Vars) : Reader Operation := do
  match ← word with
  | "rule(" =>
    let id ← literal
    expect (key ")")
    return (.rule id [], [])
  | "rule::<" =>
    let first ← bounded readTy
    let args ← readTypes
    let id ← literal
    expect (key ")")
    return (.rule id (first :: args), [])
  | "premise(" =>
    let i ← readNat
    expect (key ")")
    return (.premise i,[])
  | "weaken(" => one .lift
  | "intro(" => one .introduce
  | "specialize(" =>
    let rule ← readProofId
    let args ← readValues v
    return (.specialize args,[rule])
  | "modus_ponens(" => two .modusPonens
  | "And::intro(" => two .both
  | "And::left(" => one .left
  | "And::right(" => one .right
  | "Exists::intro(" =>
    let p ← bounded (readTerm v 0)
    expect (key ",")
    let x ← bounded (readTerm v 0)
    expect (key ",")
    one (.witness p x)
  | "Exists::elim(" =>
    let a ← readProofId
    expect (key ",")
    let b ← readProofId
    expect (key ",")
    let p ← bounded (readTerm v 0)
    expect (key ")")
    return (.eliminate p,[a,b])
  | "Eq::refl(" =>
    let x ← bounded (readTerm v 0)
    expect (key ")")
    return (.refl x,[])
  | "Eq::symm(" => one .symm
  | "Eq::trans(" => two .trans
  | "Eq::congr(" => two .congr
  | "funext(" => one .funext
  | "rewrite(" =>
    let p ← readProofId
    expect (key ",")
    let dir ← readDir
    expect (key ",")
    let loc ← readPath
    expect (key ",")
    let before ← bounded (readTerm v 0)
    expect (key ",")
    let after ← bounded (readTerm v 0)
    expect (key ")")
    return (.rewrite dir loc before after,[p])
  | "transport(" => two .transport
  | "change(" =>
    let goal ← bounded (readTerm v 0)
    expect (key ",")
    let p ← readProofId
    expect (key ",")
    let n ← readNat
    expect (key ")")
    return (.change goal n,[p])
  | "normalize(" =>
    let p ← readProofId
    expect (key ",")
    let n ← readNat
    expect (key ")")
    return (.normalize n,[p])
  | "unfold(" =>
    let id ← literal
    expect (key ",")
    let goal ← bounded (readTerm v 0)
    expect (key ",")
    one (.unfold id goal)
  | _ => failure

theorem option_ok (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl

set_option maxHeartbeats 2000000 in
theorem operation_read (v : Vars) (r : Inference) (ts : Tokens) :
    (readOperation v).run (operation v r ++ ts) =
      some ((operator r, r.references.map (label "p")),ts) := by
  cases r
  case fact id args => cases args <;>
    simp only [operation, List.append_assoc, List.cons_append, List.nil_append, readOperation,
      StateT.run_bind, read_word, option_ok, read_literal, read_expect, read_return, ty_read, type_args,
      operator, Inference.references, List.map_nil]
  all_goals
    simp only [operation, unary, binaryOp, List.append_assoc, List.cons_append, List.nil_append,
      readOperation, StateT.run_bind, read_word, option_ok, read_literal, read_expect, read_return,
      read_nat, proof_id, one, two, term_read, dir_read, path_read, value_args,
      operator, Inference.references, List.map_cons, List.map_nil]

end Alaya.Evidence.Surface
