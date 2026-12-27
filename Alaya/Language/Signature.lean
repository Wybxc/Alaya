import Alaya.Language.Planning.Plan
import Alaya.Program.Composition

/-! Pure, staged function signatures. Evidence parameters are proof
binders, never extra variables in the mathematical term context. -/
namespace Alaya.Language
open Alaya Alaya.Proof

namespace Specification

/-- Keep both spans. Replaying a generated source file can therefore
pin the header as well as the actual proof site. -/
structure Locations where
  declaration : Site
  body : Site
  deriving Repr, DecidableEq

/-- The evidence expression introduces its own telescope. In the
result-bearing case it proves the existential, with no term selected. -/
def program (c : Specification) (s : Locations) (e : Alaya.Evidence.Expression) : Program :=
  ⟨s.declaration, c.law, .contract s.body ⟨"auto", some c.allowed, [e], false⟩⟩

end Specification

inductive EvidenceType where
  | proves (p : Raw)
  | package (ty : RawTy) (post : Raw)
  | universal (ty : RawTy) (body : EvidenceType)
  | arrow (premise body : EvidenceType)
  | both (left right : EvidenceType)
  deriving Repr

namespace EvidenceType

def proposition : EvidenceType → Raw
  | .proves p => p
  | .package ty post => .app (.const "Exists" [ty]) (.lam ty post)
  | .universal ty body => all ty body.proposition
  | .arrow h body => binary "Imp" h.proposition body.proposition
  | .both a b => binary "And" a.proposition b.proposition

/-- The package result retains its mathematical type and open relation
in the public law. A proof of an arbitrary P retains P verbatim. -/
def output : EvidenceType → Option RawTy × Raw
  | .package t p => (some t, p)
  | e => (none, e.proposition)

def ofOutput : Option RawTy → Raw → EvidenceType
  | none, p => .proves p
  | some t, p => .package t p

theorem output_ofOutput (ty : Option RawTy) (p : Raw) :
    (ofOutput ty p).output = (ty, p) := by cases ty <;> rfl

theorem output_proposition (e : EvidenceType) :
    (ofOutput e.output.1 e.output.2).proposition = e.proposition := by cases e <;> rfl

end EvidenceType

structure ProofSignature where
  id : String
  params : Nat
  values : List (String × RawTy)
  proofs : List (String × EvidenceType)
  result : EvidenceType
  decreases : Option Nat := none

namespace ProofSignature

def statement (s : ProofSignature) : Raw :=
  s.values.foldr (fun a p => all a.2 p)
    (s.proofs.foldr (fun h p => binary "Imp" h.2.proposition p) s.result.proposition)

def lower (s : ProofSignature) : Law where
  id := s.id
  params := s.params
  args := s.values
  requires := s.proofs.map fun (n,p) => (n,p.proposition)
  result := s.result.output.1
  ensures := s.result.output.2
  decreases := s.decreases

theorem lower_goal (s : ProofSignature) : s.lower.goal = s.result.proposition := by
  cases s with
  | mk _ _ _ _ result _ => cases result <;> rfl

theorem lower_statement (s : ProofSignature) : s.lower.statement = s.statement := by
  simp only [Law.statement, lower_goal, statement]
  simp [lower, List.foldr_map]

def spec (s : ProofSignature) (allowed : List String) : Specification :=
  ⟨s.lower, allowed⟩

theorem fixed (s : ProofSignature) (allowed : List String) (i : Input) :
    (s.spec allowed).claim i =
      {name := s.id, definitions := i.definitions, allowed, params := s.params,
       context := i.ambient, target := s.statement} := by
  simp only [Specification.claim, spec, lower_statement]
  rfl

/-- A canonical signature exists for every law. The representability
of identifier spellings in Rust is a separate property. -/
def ofLaw (d : Law) : ProofSignature :=
  ⟨d.id, d.params, d.args, d.requires.map (fun (n,p) => (n,.proves p)),
   .ofOutput d.result d.ensures, d.decreases⟩

theorem lower_ofLaw (d : Law) : (ofLaw d).lower = d := by
  simp [lower, ofLaw, EvidenceType.output_ofOutput, List.map_map, Function.comp_def,
    EvidenceType.proposition]

theorem ofSpecification (c : Specification) :
    (ofLaw c.law).spec c.allowed = c := by simp [spec, lower_ofLaw]

end ProofSignature

/-- Binding a logical package preserves its existential commitment and
requires a continuation for every admissible witness. -/
theorem unpack_wp {A B : Type} (p : A → Prop) (body : A → Alaya.Program.Block B)
    (k : B → Prop) :
    Alaya.Program.wp (Alaya.Program.bindAt (Alaya.Program.conclude p) p body) k ↔
    (∃ x, p x) ∧ ∀ x, p x → Alaya.Program.wp (body x) k := by
  rw [Alaya.Program.wp_bindAt, Alaya.Program.conclude_post]

run_meta Alaya.Language.audit [``EvidenceType.output_ofOutput, ``EvidenceType.output_proposition,
  ``ProofSignature.lower_goal, ``ProofSignature.lower_statement, ``ProofSignature.fixed,
  ``ProofSignature.lower_ofLaw, ``ProofSignature.ofSpecification,
  ``unpack_wp]
#print axioms ProofSignature.lower_statement
#print axioms unpack_wp

end Alaya.Language
