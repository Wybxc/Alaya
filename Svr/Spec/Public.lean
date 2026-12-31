import Svr.Spec.Contract
import Svr.Spec.Correctness
import Svr.Spec.Assertion
import Svr.Semantics.Storage

namespace Svr.Spec
open Svr.Rust Svr.Semantics

/-- Contract locations are the saved lender fields, in parameter order.
On return the result and every new field value follow the input snapshot. -/
def finalSlots (sg : Signature) : List Nat :=
  List.range' (sg.inputs.length + sg.resultWidth) sg.ownedTypes.length

@[simp] def observations (sg : Signature) (s r : Values) : Values :=
  ofFields (snapshot s 0 sg.inputs.length ++ r.data)

abbrev Declaration := Option SpatialFormula

namespace Declaration

def rest (ids : List Nat) (p : SpatialFormula) := ids.filter (!p.keys.contains ·)

/-- The selected fields and the implicit frame partition the actual ABI.
No clause adds a second copy of a lent field or owns a by-value argument. -/
def Fits (types : List ScalarType) (ids : List Nat) : Declaration → Prop
  | none => True
  | some p =>
    p.balanced = true ∧ ids.Nodup ∧ types.length = ids.length ∧
    (p.keys ++ rest ids p).Perm ids ∧
    ∀ key ∈ p.keys, (types[ids.idxOf key]?.any fun ty => ty.layout.size > 0) = true

instance (types ids view) : Decidable (Fits types ids view) := by
  cases view <;> unfold Fits <;> infer_instance

@[simp] def restrict (s : Values) (claim : Prop) : Declaration → Prop
  | none => claim
  | some p => claim ∧ p.holds s

end Declaration

/-- Exactly the information a client may use. The ABI specifies which
owner cells must be returned. The relation never sees private temporaries. -/
structure PublicSpec where
  signature : Svr.Rust.Signature
  requires : Values → Prop
  ensures : Values → Values → Prop
  before : Declaration := none
  after : Declaration := none
  beforeFits : Declaration.Fits signature.ownedTypes signature.tail before
  afterFits : Declaration.Fits signature.ownedTypes (finalSlots signature) after
  mode : Correctness := .total

/-- Even a function with no explicit postcondition must return a loan
of a subobject with the declared pointee type. -/
def allowedResult : Option (List Int) → Int → Prop
  | none, _ => True
  | some choices, z => z ∈ choices

/-- These are the logical constraints on an already owned vector of
typed fields. They never supply a second copy of the storage. -/
@[simp] def PublicSpec.inputClaims (spec : PublicSpec) (s : Values) : Prop :=
  Declaration.restrict s (spec.requires s) spec.before

@[simp] def PublicSpec.outputClaims (spec : PublicSpec) (s r : Values) : Prop :=
  Declaration.restrict (observations spec.signature s r) (spec.ensures s r) spec.after

def PublicSpec.contract (spec : PublicSpec) : Contract Values Values where
  pre s := fits s 0 spec.signature.inputs ∧ s.data.length = spec.signature.inputs.length ∧
    spec.inputClaims s
  post s r := fits r 0 spec.signature.outputs ∧ r.data.length = spec.signature.outputs.length ∧
    allowedResult spec.signature.resultChoices (r 0) ∧
    spec.outputClaims s r

def PublicSpec.clauses (signature : Svr.Rust.Signature) (pre post : Values → Prop)
    (mode : Correctness := .total) : PublicSpec where
  mode := mode
  signature := signature
  requires := pre
  ensures s r := post (observations signature s r)
  before := none
  after := none
  beforeFits := trivial
  afterFits := trivial

def PublicSpec.withViews (api : PublicSpec) (before after : Declaration)
    (ok : Declaration.Fits api.signature.ownedTypes api.signature.tail before ∧
      Declaration.Fits api.signature.ownedTypes (finalSlots api.signature) after) : PublicSpec :=
  {api with before, after, beforeFits := ok.1, afterFits := ok.2}

abbrev Interface := List PublicSpec

/-- Refinement keeps the complete ABI, including returned references and
the order of mutable arguments. -/
structure Refines (implementation api : PublicSpec) : Prop where
  signature : implementation.signature = api.signature
  guarantee : implementation.mode.covers api.mode
  pre : ∀ s, api.contract.pre s → implementation.contract.pre s
  post : ∀ s r, api.contract.pre s → implementation.contract.post s r → api.contract.post s r

end Svr.Spec
