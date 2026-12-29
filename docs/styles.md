# Compare ways of writing a proof

Start with [list associativity](../experiments/proof-strategies/src/lists.rs). All four
proofs use the same polymorphic statement and three allowed library
references. The library also contains associativity itself, so leaving it
off the list matters.

| Style | What the reader can see in the induction step |
| --- | --- |
| Tactic | `simp` names the equations and the induction hypothesis. Run the proof or expand the definitions to see the intermediate expressions. |
| Calculation | Each equality shows the next expression. The endpoints must match the current goal. Each line can call a different procedure. |
| Declarative | `have` states the result on the tail. `show` states the resulting goal and limits search to the named facts. |
| Program | A call specializes the induction hypothesis. The returned fact can be passed to another procedure. |

For a checked source language with named proof values, see the
[proof module guide](language.md). These four examples use the lower-level
strategy API.

## Try the same problem four ways

Run the following commands from the checkout. Omit the final directory from
the Cargo command for just a CSV on standard output.

```sh
cargo run --manifest-path experiments/Cargo.toml --locked -p strategies --bin compare -- /tmp/alaya-styles
lake -d experiments/proof-strategies build alaya-check
lake -d experiments/proof-strategies exe alaya-check /tmp/alaya-styles/append_assoc.claim.json /tmp/alaya-styles/append_assoc.calculation.json
lake -d experiments/proof-strategies exe alaya-check --expressions /tmp/alaya-styles/eval_subst.claim.json /tmp/alaya-styles/eval_subst.program.json
```

Each row has one claim and four certificates. Change the proof filename
without changing the claim. The final two rows need the expression library.
Run this comparison separately when evaluating proof styles.

These are **numbers of submitted proof nodes**, including shared base cases
and any local lemmas. A node can encode terms of widely varying size.
The counts describe the example implementations. They do not measure
readability, proving time or kernel cost.

| Theorem | Tactic | Calculation | Declarative | Program |
| --- | ---: | ---: | ---: | ---: |
| double_is_even | 4 | 4 | 4 | 4 |
| append_assoc | 40 | 35 | 38 | 38 |
| map_comp | 40 | 39 | 39 | 38 |
| reverse_reverse | 92 | 91 | 93 | 92 |
| filter_length_le | 54 | 55 | 54 | 54 |
| simplify_sound | 79 | 81 | 77 | 79 |
| eval_subst | 100 | 102 | 98 | 100 |

## Where to spend detail

- [Constructing a witness](../experiments/proof-strategies/src/styles.rs) is enough for
  `double_is_even`. The remaining calculation is reflexivity. Here all four
  styles produce byte-for-byte identical evidence.
- [Mapping twice](../experiments/proof-strategies/src/styles/lists.rs) benefits from displaying
  the intermediate list with head `g(f(x))`. Type inference and β-conversion
  handle the composed function.
- Reversing twice uses a separate proof of
  [reverse over append](../experiments/proof-strategies/src/collections.rs). All four styles
  can share it. A forward application exposes the particular decomposition
  used in this proof.
- The filter bound is an inequality. Its calculation proves the length of
  the selected list, then applies a monotonicity theorem. Keeping the last
  step outside the equality chain avoids encoding an inequality as equality.
- [Expression simplification and substitution](../experiments/proof-strategies/src/styles/expressions.rs)
  share an induction strategy. The declarations differ in how they transform
  the expression and its evaluation environment. The substitution example
  introduces a lambda in the environment. The expression datatype itself
  has no binding constructor.

The declarative and program proofs of associativity also produce identical
certificates. To preserve the author's choice of reasoning, keep the source.
To check whether every required assertion was proved, keep an independently
specified set of [obligations](obligations.md) as well.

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
| [Reversal](target-proofs/reverse.md) | [Scalar loops](programs/pure.md#loops) check entry, back edges, decrease and exit. | Relate a moving chain of boxes to existential list witnesses and preserve node identities. |
| [Counter calls](target-proofs/calls.md) | [Inline field calls](../examples/proof-mode/examples/fields.rs) select a resolved direct call. [Lean specifications](../Svr/Logic/Program/Spec.lean) support framing and sequencing. | A Rust caller quantifies over an implementation and an abstract state predicate, then uses the contract twice. |
| [Restoration](target-proofs/restoration.md) | [Generic proofs](../examples/proof-mode/src/lib.rs) cover return and reborrow. [A Lean client](../tests/integration/language/SpatialBook.lean) uses a Rust proof after a physical store. | Explain both loan returns at their program points using the same authored argument. |
| [Indexed update](target-proofs/indexed.md) | [Current program fragment](programs/pure.md#what-is-supported) includes scalar field projections and exclusive reborrows. | Combine recursive executable calls, library predicates and higher-order specifications. |
| [Concurrency](target-proofs/once.md) and [other logics](target-proofs/other-logics.md) | [Project-owned interpretations](modules.md#choose-an-interpretation) can define types and rules. | Exercise atomic invariants, ordered contexts and potentially overlapping witnesses. These are open design cases. |

Run `cargo xtask test-examples` for the executable examples and guide
snippets. The [proof tests](testing.md) also check independent Lean
statements. Neither command is a pass count for the target corpus.
