import Svr.Spec.Contract
import Svr.Semantics.Scalar
import Svr.Rust.CFG

namespace Svr.Spec
open Svr.Rust Svr.Semantics

/-- Exactly the information a client may use. The ABI specifies which
owner cells must be returned. The relation never sees private temporaries. -/
structure PublicSpec where
  layout : Layout
  requires : Store → Prop
  ensures : Store → Store → Prop

def PublicSpec.contract (spec : PublicSpec) : Contract Store Store where
  pre s := fits s 0 spec.layout.inputs ∧ spec.requires s
  post s r := fits r 0 spec.layout.outputs ∧ spec.ensures s r

def PublicSpec.clauses (layout : Layout) (pre post : Store → Prop) : PublicSpec where
  layout := layout
  requires := pre
  ensures s r := post fun i =>
    if i < layout.inputs.length then s i else r (i - layout.inputs.length)

abbrev Interface := List PublicSpec

/-- Refinement keeps the complete ABI, including returned references and
the order of mutable arguments. -/
structure Refines (implementation api : PublicSpec) : Prop where
  layout : implementation.layout = api.layout
  pre : ∀ s, api.contract.pre s → implementation.contract.pre s
  post : ∀ s r, api.contract.pre s → implementation.contract.post s r → api.contract.post s r

end Svr.Spec
