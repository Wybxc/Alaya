# Reading proof values

Each comparison starts with a fixed proposition. First read the source
without solver output. Identify the premises, explain which expression
changes and point to the exact call or binding that justifies the change.
Then remove a premise or swap two reasons and locate the first rejection.

| Question | Main example | Contrast or control |
| --- | --- | --- |
| Where do the bounds come from? | [Two explicit method calls](../../../../examples/proofs/src/steps.rs) | [Endpoints in a calculation](../../language/calculations.rs) |
| May the caller return an unopened package? | [Proof parameters and results](../../../../examples/proofs/src/values.rs) | [Scope and assertion controls](../../language/controls.py) |
| Which subterm does the induction hypothesis change? | [Lists and reversal](../../../../examples/proofs/src/structural.rs) | [Checked declaration](../../language/StructuralBook.lean) |
| Which operation drops a zero? | [Simplification](../../../../examples/laws/src/simplify_law.rs) | [Named equalities](simplifier/named.rs) and [generated evidence](../../../../experiments/expression-transforms/proofs/simplify_law/proof.rs) |
| Which environment applies under a lambda? | [Transport](../../../../examples/laws/src/transport.rs) | [Named judgments](substitution/judgments.rs) and [casts](../../../../examples/laws/src/typing.rs) |
| Which upper bound actually returns? | [Client with holes](../../../../examples/limits/client/src/proofs.rs) | [Closed proof](../../../../examples/limits/client/src/direct.rs), [generated evidence](../../limits/proofs/direct/proof.rs) and [repacked witness](three/repack.rs) |

`cargo xtask test comparison` checks the alternate presentations
here. The two closed variants use the same declaration and profile as their
reference proof. The repacked witness and a forced fresh invocation are
checked logically and rejected by the return checker. The main client is
also checked with isolated public artifacts by `cargo xtask test links`.

Alaya owns [canonical derivation recovery](../../language/derivations.py).
Generated proof text documents one derivation. A reader can follow named
steps in the original program without reconstructing a solver transcript.
The [model choice](../../../../docs/language.md#reading-a-proof)
is based on reviewing source and checking the examples. No human reading
times or error rates have been measured.
