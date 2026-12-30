# Compare ways of writing a proof

The [proof corpus](../tests/integration/laws/corpus/README.md) compares
short arguments with versions that name each intermediate equality or
typing judgment. The tests check both presentations against the same
statement. Try changing a premise in one version and inspect where the
checker reports the failure.

For a small example, compare the [calculation](../examples/laws/src/simplify_law.rs)
with [named steps](../tests/integration/laws/corpus/simplifier/named.rs).
The [substitution proof](programs/substitution.md) illustrates how a
single higher-order premise can be used in two induction cases.

Run `cargo xtask test comparison` to check the alternatives.

## Target proofs and current support

The [target proof corpus](target-proofs/README.md) describes arguments
we would like to read. Its blocks are pseudocode. The table below
connects them to independently checked work in this checkout. A proof
of a rule in Lean and a way to use that rule from Rust are separate
milestones.

| Design question | What you can check today | What the target adds |
| --- | --- | --- |
| [Equations and induction](target-proofs/lists.md) | [Structural proofs](../examples/proofs/src/structural.rs) prove associativity, reverse over append and involution. | Keep the interesting rewrites visible while inferring routine congruence steps. |
| [Resource use](target-proofs/resources.md) | [BI library](../examples/proof-mode/src/lib.rs) proves frame, wand and branch laws, with explicit evidence for copying. | Infer the untouched part from the premises and conclusion, with an explanation of the split. |
| [Segments](target-proofs/segments.md) | [Structural induction](../examples/proofs/src/structural.rs) and [quantified spatial proofs](proof-mode.md#return-a-field-with-its-final-value) work separately. | Induct on data, open a recursive predicate, rewrite an address and build a quantified restoration rule in one argument. |
| [Reversal](target-proofs/reverse.md) | [A two-field loop](../examples/proof-mode/examples/transfer.rs) preserves ownership and an existential relation between the two values. | Relate a moving chain of boxes to existential list witnesses and preserve node identities. |
| [Counter calls](target-proofs/calls.md) | [Inline field calls](../examples/proof-mode/examples/fields.rs) select a resolved direct call. [Lean specifications](../Svr/Logic/Program/Spec.lean) support framing and sequencing. | A Rust caller quantifies over an implementation and an abstract state predicate, then uses the contract twice. |
| [Restoration](target-proofs/restoration.md) | [Generic proofs](../examples/proof-mode/src/lib.rs) cover return and reborrow. [A Lean client](../tests/integration/language/SpatialBook.lean) uses a Rust proof after a physical store. | Explain both loan returns at their program points using the same authored argument. |
| [Indexed update](target-proofs/indexed.md) | [Current program fragment](programs/pure.md#what-is-supported) includes scalar field projections and exclusive reborrows. | Combine recursive executable calls, library predicates and higher-order specifications. |
| [Concurrency](target-proofs/once.md) and [other logics](target-proofs/other-logics.md) | [Project-owned interpretations](modules.md#choose-an-interpretation) can define types and rules. | Exercise atomic invariants, ordered contexts and potentially overlapping witnesses. These are open design cases. |

Run `cargo xtask test-examples` for the executable examples and guide
snippets. The [proof tests](testing.md) also check independent Lean
statements. Neither command is a pass count for the target corpus.
