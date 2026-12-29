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
