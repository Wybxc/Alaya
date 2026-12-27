import Alaya.Evidence.Bounds
import Alaya.Language.Checking.Module

/-! Relative completeness for the external answers to a fixed proof
program. These can include subgoals of a partial author expression.
No source declarations or new obligations come from the answer file. -/
namespace Alaya.Language.Answers
open Alaya Alaya.Proof Alaya.Evidence

abbrev Named := List (String × Expression)

def quoteAll (xs : List Answer) : Named :=
  xs.map fun a => (a.path, quoteProof a.evidence)

/-- This is the deterministic pass used by the expression checker. -/
def close (xs : Named) : Except String (List Answer) :=
  xs.mapM fun (name,e) => do
    let d ← (elaborate e).mapError fun msg => s!"{name}: {msg}"
    return ⟨name, d⟩

theorem paths (xs : List Answer) :
    (quoteAll xs).map Prod.fst = xs.map Answer.path := by
  simp [quoteAll, Function.comp_def]

theorem explicit (xs : List Answer) : ∀ p ∈ quoteAll xs, p.2.HoleFree := by
  intro p mem
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
  exact holeFree a.evidence

/-- The resolver, scope and permissions may differ at each leaf. Only
successful compilation is needed to recover its references. -/
def Compiled (d : Proof.Certificate) : Prop :=
  ∃ (s : Signature) (r : Resolver s) (tr : Translation) (claim : Claim)
    (rules : Std.TreeMap Alaya.Id (Rule × Lean.Expr)) (value : Lean.Expr),
      Alaya.Proof.compile r tr claim rules d = .ok value

theorem quote_close (xs : List Answer) (ok : ∀ a ∈ xs, Compiled a.evidence) :
    close (quoteAll xs) = .ok xs := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    obtain ⟨_,_,_,_,_,_,pass⟩ := ok a (by simp)
    specialize ih (fun x h => ok x (List.mem_cons_of_mem _ h))
    unfold close quoteAll at *
    rw [List.map_cons, List.mapM_cons]
    dsimp only
    rw [(compiled_complete pass).2.1, ih]
    rfl

def verify (i : Input) (book : Book) (terms : Named) (name : Lean.Name) :
    Except String (Lean.MetaM CheckedModule) :=
  (close terms).map fun answers => checkBook i book answers name

/-- Quoting the submitted answers preserves the *entire* independent
checker action, including regeneration of the program, fill sites, policy
and the assembly. This does not claim that every statement admits a
program or that a discovery procedure can find its proof. -/
theorem same_checker (i : Input) (book : Book) (xs : List Answer) (name : Lean.Name)
    (ok : ∀ a ∈ xs, Compiled a.evidence) :
    verify i book (quoteAll xs) name = .ok (checkBook i book xs name) := by
  rw [verify, quote_close xs ok]
  rfl

def encode (answers : List Answer) : Lean.Json := Lean.Json.mkObj [
  ("format", "alaya/evidence/1"), ("answers", .arr (answers.map fun a =>
    Lean.Json.arr #[a.path, Protocol.encodeCertificate a.evidence]).toArray)]

def parse (data : String) : Except String Named :=
  (Lean.Json.parse data).bind Evidence.Codec.decodeBundle

def fromExpressions (i : Input) (ir data : String) (name : Lean.Name) :
    Lean.MetaM CheckedModule := do
  let book ← readBook ir
  match (parse data).bind (fun terms => verify i book terms name) with
  | .error msg => throwError "evidence: {msg}"
  | .ok replay => replay

run_meta Alaya.Language.audit [``paths, ``explicit, ``quote_close, ``same_checker]
#print axioms same_checker

end Alaya.Language.Answers
