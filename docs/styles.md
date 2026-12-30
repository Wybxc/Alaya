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
| [Resource use](target-proofs/resources.md) | [BI proofs](../examples/proof-mode/src/lib.rs) use wands and alternative branches. Tuple subproofs can frame unused inputs. | Explain each implicit split at the point where simultaneous demands conflict. |
| [Segments](target-proofs/segments.md) | [Join, cut and refocus](../examples/proof-mode/examples/segments.rs) combine structural induction, rewriting, existential nodes and a restoration wand. | Infer more of the witnesses when folding a recursive assertion. |
| [Reversal](target-proofs/reverse.md) | [Arena reversal](../examples/proof-mode/examples/reverse.rs) relinks an arbitrary finite chain. The invariant relates two disjoint lists to the original node sequence. | Repeat the argument for separately allocated boxes and payloads. |
| [Counter calls](target-proofs/calls.md) | [Two attempts](../examples/proof-mode/examples/operations.rs) use an unknown counter operation. [Three replacements](../examples/proof-mode/examples/replace.rs) use user predicates, a saved frame and actual return values. | Quantify over a state representation chosen by the caller, including captured environments. |
| [Restoration](target-proofs/restoration.md) | [Generic proofs](../examples/proof-mode/src/lib.rs) cover return and reborrow. A [Lean client](../tests/integration/language/SpatialBook.lean) uses a Rust proof after a physical store. | Explain both loan returns at their program points using the same authored argument. |
| [Indexed update](target-proofs/indexed.md) | [An independent client](../tests/differential/programs/spatial_calls.py) calls across packages and preserves another cell. | Combine recursive executable calls, library predicates and higher-order specifications. |
| [Other logics](target-proofs/other-logics.md) | [Two ordinary proof modules](../examples/proofs/examples/judgments.rs) check ordered framing and overlapping outcomes. [Independent Lean statements](../tests/integration/language/Judgments.lean) distinguish order and exact coverage. | Derive these judgments from the semantics of a language of nondeterministic commands. |
| [Concurrency](target-proofs/once.md) | [Project-owned interpretations](modules.md#choose-an-interpretation) can register additional rules. | Verify atomic updates and invariant protocols in the Rust frontend. |

Run `cargo xtask test-examples` for the executable examples and guide
snippets. The [proof tests](testing.md) also check independent Lean
statements. Neither command is a pass count for the target corpus.
