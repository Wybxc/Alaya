import Svr.Spec.Contract
import Svr.Semantics.Scalar
import Svr.Rust.CFG

namespace Svr.Spec
open Svr.Rust Svr.Semantics

/-- Exactly the information a client may use. The ABI specifies which
owner cells must be returned. The relation never sees private temporaries. -/
structure PublicSpec where
  signature : Svr.Rust.Signature
  requires : Values → Prop
  ensures : Values → Values → Prop

/-- Even a function with no explicit postcondition must return a loan
of a subobject with the declared pointee type. -/
def allowedResult : Option (List Int) → Int → Prop
  | none, _ => True
  | some choices, z => z ∈ choices

def PublicSpec.contract (spec : PublicSpec) : Contract Values Values where
  pre s := fits s 0 spec.signature.inputs ∧ s.data.length = spec.signature.inputs.length ∧ spec.requires s
  post s r := fits r 0 spec.signature.outputs ∧ r.data.length = spec.signature.outputs.length ∧
    allowedResult spec.signature.resultChoices (r 0) ∧ spec.ensures s r

def PublicSpec.clauses (signature : Svr.Rust.Signature) (pre post : Values → Prop) : PublicSpec where
  signature := signature
  requires := pre
  ensures s r := post (ofFields (snapshot s 0 signature.inputs.length ++ r.data))

abbrev Interface := List PublicSpec

/-- Refinement keeps the complete ABI, including returned references and
the order of mutable arguments. -/
structure Refines (implementation api : PublicSpec) : Prop where
  signature : implementation.signature = api.signature
  pre : ∀ s, api.contract.pre s → implementation.contract.pre s
  post : ∀ s r, api.contract.pre s → implementation.contract.post s r → api.contract.post s r

end Svr.Spec
