import Svr.Logic.Program.Adequacy
import Svr.Semantics.ABI

/-! Functional claims are consequences of Noel total adequacy. -/
namespace Svr.Logic
open Svr.Semantics Svr.Spec Spatial

theorem Provides.execute {image : Image} {api : PublicSpec} (p : Provides image api)
    (proved : api.mode = .total)
    (s : Values) (input : api.contract.pre s) :
    ∃ r, Execution image s r ∧ api.contract.post s r :=
  (total (frameTheorem p) proved).result (frameTheorem p) s input

theorem Provides.valid {image : Image} {api : PublicSpec} (p : Provides image api)
    (proved : api.mode = .total) :
    api.contract.Valid := by
  intro s pre
  obtain ⟨r, _, ok⟩ := p.execute proved s pre
  exact ⟨r, ok⟩

def Implements (run : Nat → Values → Result) (api : PublicSpec) : Prop :=
  ∀ s, api.contract.pre s → ∃ r, (∃ n, ∀ fuel ≥ n, run fuel s = .returned r) ∧ api.contract.post s r

theorem Provides.implements {image : Image} {api : PublicSpec} (p : Provides image api)
    (proved : api.mode = .total) :
    Implements image.run api := by
  intro s pre
  obtain ⟨r, ran, ok⟩ := p.execute proved s pre
  exact ⟨r, ran.runs.returns, ok⟩

/-- A byte caller observes all and only the declared output fields, including
the final fields of any mutable arguments. -/
def ImplementsBytes (run : Nat → Radium.Value → ByteResult) (api : PublicSpec) : Prop :=
  ∀ input xs, decodeABI api.signature.inputs input = some xs → api.contract.pre (ofFields xs) →
    ∃ r output, api.contract.post (ofFields xs) r ∧
      decodeABI api.signature.outputs output = some (snapshot r 0 api.signature.outputs.length) ∧
      ∃ n, ∀ fuel ≥ n, run fuel input = .returned output

theorem Provides.implementsBytes {image : Image} {api : PublicSpec} (p : Provides image api)
    (proved : api.mode = .total) :
    ImplementsBytes image.runBytes api := by
  intro input xs decoded pre
  obtain ⟨r, ⟨n, run⟩, post⟩ := p.implements proved (ofFields xs) pre
  refine ⟨r, encodeABI api.signature.outputs r, post, decode_encodeABI p.outputs post.1, n, ?_⟩
  intro fuel ge
  simp only [Image.runBytes, p.signature, decoded, run fuel ge]

run_meta Alaya.Language.audit [``Provides.execute, ``Provides.valid, ``Provides.implements, ``Provides.implementsBytes]

end Svr.Logic
