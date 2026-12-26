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

## Checks

`lake test` runs [the named evidence tests](../AlayaTest/Evidence.lean)
including the axiom audit, malformed names, an unfilled hole, an
undischarged assumption, a cycle and an unauthorized rule.
[The certificate suite](../AlayaTest/Certificates.lean) compares the
serialized scopes and steps after re-elaboration before validation.
