import Alaya.Language.Wire

/-! The verifier links a theorem implementation. The public rule,
its permissions and the entire catalog seen by Rust stay fixed. A name
alone is insufficient. Alaya checks the generated term in the kernel. -/
namespace Alaya.Language
open Alaya Alaya.Proof

def Basis.withProvider (b : Basis) (id : String) (decl : Lean.Name) : Basis :=
  {b with env := {b.env with rules := b.env.rules.map fun r =>
    {r with theoremName := if r.id = id then decl else r.theoremName}}}

theorem Basis.provider_catalog (b : Basis) (id : String) (decl : Lean.Name) :
    Codec.basis (b.withProvider id decl) = Codec.basis b := by
  unfold Codec.basis Protocol.catalog
  simp only [Basis.withProvider, List.map_map, Function.comp_def]
  rfl

theorem Basis.provider_rules (b : Basis) (id : String) (decl : Lean.Name) (r : Rule) :
    r ∈ (b.withProvider id decl).env.rules ↔
    ∃ old ∈ b.env.rules, r.id = old.id ∧ r.params = old.params ∧
      r.statement = old.statement ∧ r.theoremName = if old.id = id then decl else old.theoremName := by
  simp only [withProvider, List.mem_map]
  constructor
  · rintro ⟨old, mem, rfl⟩
    exact ⟨old, mem, rfl, rfl, rfl, rfl⟩
  · rintro ⟨old, mem, idOk, args, law, link⟩
    refine ⟨old, mem, ?_⟩
    cases r
    simp only at idOk args law link
    subst_vars
    rfl

run_meta Alaya.Language.audit [``Basis.provider_catalog, ``Basis.provider_rules]
#print axioms Basis.provider_catalog
end Alaya.Language
