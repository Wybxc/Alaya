# Reading proof values

Each comparison starts with a fixed proposition. First read the source
without solver output. Identify the premises, explain which expression
changes and point to the exact call or binding that justifies the change.
Then remove a premise or swap two reasons and locate the first rejection.

| Question | Main example | Contrast or control |
| --- | --- | --- |
| Where do the bounds come from? | [Two explicit method calls](https://github.com/Wybxc/Alaya/blob/main/tests/language/steps.rs) | [Endpoints in a calculation](https://github.com/Wybxc/Alaya/blob/main/tests/language/calculations.rs) |
| May the caller return an unopened package? | [Proof parameters and results](https://github.com/Wybxc/Alaya/blob/main/rust/alaya/tests/books/values.rs) | [Scope and assertion controls](https://github.com/Wybxc/Alaya/blob/main/scripts/controls.py) |
| Which subterm does the induction hypothesis change? | [Lists and reversal](https://github.com/Wybxc/Alaya/blob/main/tests/language/structural.rs) | [Checked declaration](https://github.com/Wybxc/Alaya/blob/main/tests/language/StructuralBook.lean) |
| Which operation drops a zero? | [Simplification](../crates/examples/src/simplify_law.rs) | [Named equalities](simplifier/named.rs) and [generated evidence](../fixtures/m2/explicit.proof.rs) |
| Which environment applies under a lambda? | [Transport](../crates/examples/src/transport.rs) | [Named judgments](substitution/judgments.rs) and [casts](../crates/examples/src/typing.rs) |
| Which upper bound actually returns? | [Client with holes](../crates/limit-client/src/proofs.rs) | [Closed proof](../crates/limit-client/src/direct.rs), [generated evidence](../proofs/limits/direct/proof.rs) and [repacked witness](three/repack.rs) |

`bash scripts/verify.sh comparison` checks the alternate presentations
here. The two closed variants use the same declaration and profile as their
reference proof. The repacked witness and a forced fresh invocation are
checked logically and rejected by the return checker. The main client is
also checked with isolated public artifacts by `bash scripts/verify.sh links`.

Alaya owns [canonical derivation recovery](https://github.com/Wybxc/Alaya/blob/main/scripts/derivations.py).
Generated proof text documents one derivation. A reader can follow named
steps in the original program without reconstructing a solver transcript.
The [model choice](https://github.com/Wybxc/Alaya/blob/main/docs/language.md#reading-a-proof)
is based on reviewing source and checking the examples. No human reading
times or error rates have been measured.
