# Named proof expressions

Import `Alaya.Evidence` to turn a successful proof proposal into explicit
evidence for a fixed judgment. This module is optional. Neither the
kernel nor the standalone validator imports it.

```lean
import Alaya.Evidence

open Alaya Alaya.Proof Alaya.Evidence

def d : Proof.Certificate :=
  ⟨#[⟨0, .assumption (.const "True")⟩],
    #[⟨1, .hyp 0⟩, ⟨0, .intro 0⟩], 1⟩

example : (quoteProof d).HoleFree := holeFree d
example : elaborate (quoteProof d) = .ok d := by rfl
```

A proof expression has named scopes, named bindings and a result.
A scope introduces either a mathematical variable or a local assumption.
The two namespaces for scopes and bindings are separate. The heads take
typed terms, type arguments, rule identities, directions, rewrite paths
and fuel as needed. Proof arguments refer to named bindings. Numbered
hypotheses are relative to the actual assumption stack. An unresolved
local name or hole is an error in the deterministic elaborator.

## What is proved

* [Expression](../Alaya/Evidence/Expression.lean) defines the syntax
  and the deterministic `elaborate` function. This step resolves names
  and arities. It has no solver, authorization table or target oracle.
* [Quotation](../Alaya/Evidence/Quotation.lean) gives the inverse on
  bounded input. `roundtrip_head` covers every constructor of
  `Proof.Inference`. `quote_exact` reconstructs the original certificate,
  including shared uses and all submitted steps. `same_validator` gives
  equality of the validation actions for the same environment, claim
  and destination name.
* [Bounds](../Alaya/Evidence/Bounds.lean) proves `compile_ordered` and
  `compiled_complete`. A successful certificate compilation implies
  the required bounds. One gets a hole-free expression, exact recovery
  and the identical validation action. The proof analyzes the compiler's
  definitions and adds no rule to the checker.

A syntactically complete expression can still refer to an inaccessible
hypothesis, a later step or an unauthorized rule. Keep the original
claim, library, local definitions, permissions and context under verifier
control and pass the elaborated proposal to `Alaya.Proof.validate`.
Compilation alone does not imply kernel acceptance. This result concerns
one obligation. It asserts no completeness of a search strategy or
of a concrete source parser.

## Successful validation

[Alaya.Proof.Acceptance](../Alaya/Proof/Acceptance.lean) is an optional
postcondition library for the existing `validate` action. Use
`validated_checked` for its pure projections. Given an actual successful
transition in a fixed MetaM session, the theorem provides

* the registry and compilation result for that claim and certificate,
* a successful `Environment.authorize` call on its exact allowed list,
* a checked local judgment for that claim's context, parameters and target.

For clients that need the provenance of the compiler arguments,
`validated_iff` characterizes the same transition as construction
followed by kernel acceptance of the same declaration. `Built` ties
the authorized table to the native rule loader, the translation to the
original claim and the compiler result to the declaration's value.
`KernelChecked` records the actual environment and options used for
`checkedExtension`. The extension always enables kernel checking.
`validated_stage` shows that standalone validation projects the declaration
from the same transition used for publication. `staged_trace` identifies
the successor with the environment produced by the kernel on that
declaration. Standalone validation leaves the caller's environment untouched.
`Runs` describes the Lean definition of the transition on the same
input state. IO primitives, environment access, expression construction
and the kernel remain opaque here.

[Authorization](../Alaya/Proof/Authorization.lean) proves lookup
preservation through the two map-building passes. Combined with the
compiler traversal, [validated_facts](../Alaya/Evidence/Acceptance.lean)
shows that every direct fact in every step is allowed and comes from
the given catalog, even if unused by the final step. This constrains
direct references. It imposes no additional restriction on what a
registered theorem itself may use.

The same module proves `validated_complete` and `validated_replay`.
The quotation is hole-free and elaborates to the original certificate.
The resulting action has the same successful transition, at the same
initial state. Installation, source parsing and publication in a client
remain separate obligations.

## Checks

`lake -d tests test` runs [the named evidence tests](../tests/lean/AlayaTest/Evidence.lean)
including the axiom audit, malformed names, an unfilled hole, an
undischarged assumption, a cycle and an unauthorized rule.
[The certificate suite](../tests/lean/AlayaTest/Certificates.lean) compares the
serialized scopes and steps after re-elaboration before validation.
[Acceptance tests](../tests/lean/AlayaTest/Acceptance.lean) exercise a second
validation before installation, an occupied name after installation,
duplicate and unknown permissions, a free variable and an unused
unauthorized step. They audit the trace, lookup and quotation theorems.
