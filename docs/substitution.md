# Substitution in an actual Rust visitor

The [runtime](../crates/transform/src/lib.rs) takes ownership of its input,
a 64-bit slot and a shared reference to the replacement. The replacement
may itself contain the slot. Each matching leaf is copied once. There is
no recursive call on the replacement. [Rust tests](../crates/transform/tests/substitution.rs)
exercise both bounds, a missing slot, repeated leaves and a self-reference.

```sh
cargo test --locked -p svr-transform -p svr-driver
bash scripts/extract.sh
lake build TransformProof
```

[The driver](../crates/driver/src/main.rs) builds the original runtime and
passes the resulting rlib to rustc. It checks the typed entry, recursive
calls, slot, shared argument and clone call in the MIR dump for the pinned
compiler. The [extractor](../crates/driver/src/substitution.rs) emits a
small program containing the guard, actions, constructors and operands.
Each branch takes its effect from that program. The source renderer and
evaluator share the same data. The [source theorem](../Svr/Transform/Source.lean)
requires byte equality including the crate root and qualified import.
The implementation theorem also requires the linked expression declaration
and its runtime crate root.

[Execution](../Svr/Transform/Execute.lean) reuses the owned store, moves,
binary construction, left-to-right faults and recursive calls of the first
visitor. Cloning the immutable replacement traverses its tree into fresh
owned boxes. The model abstracts unobservable addresses, allocation failure
and machine stack size. It assumes a valid live shared reference, the
standard derived Clone semantics and the source-to-machine boundary in
[runtime.md](runtime.md). MIR inspection guards the frontend experimentally.
The proof concerns the source semantics.

[Refinement](../Svr/Transform/Refinement.lean) characterizes **every** depth
budget, including the clone traversal. If a leaf matches, its cost is one
plus the height of the replacement. If the slot never occurs, depth is
independent of that height. This implies determinism, termination under
sufficient fuel and absence of invalid moves. The wrong guard and a
double-move mutation have explicit counterexamples.

## Agreement on variables

The [Rust proof](../crates/examples/src/substitution_law.rs) splits the
mathematical argument at the variable case. Its private lemma
`eval_with` takes a pointwise premise

```rust
variables: fn(i: Nat) -> proof!(eval(s(i), env) == mapped(i))
```

and proves `eval(subst(s, e), env) == eval(e, mapped)` by induction.
The variable branch uses `variables(i)`. An addition or multiplication
passes the very same premise on to **both** smaller trees. The public
theorem supplies the function `|i| eval(s(i), env)` and proves the
premise by beta conversion. [Five complete versions](../corpus/variables/README.md)
compare how much of this structure is visible in the Rust file.

The [initial profile](../Svr/Transform/Law.lean) has eight constructor
equations, induction, cut and equality transitivity. The [module
checker](expressions.md#a-whole-explicit-file) reconstructs 26 fixed
helper obligations and one public obligation. The [program](../proofs/substitution_law/program.json)
is 14,850 bytes and its [canonical Rust evidence](../proofs/substitution_law/proof.rs)
is 6,107 bytes. Its 6,284-byte JSON counterpart is a round-trip control.
The [source tests](../scripts/variables.py) include mismatched variable
indices, the old environment in place of the new one, a discarded
premise and a changed verifier profile.

[The link](../TransformProof.lean) supplies an independent Lean type for
the public theorem and specializes it to the one-slot replacement.
[Dependency checks](../scripts/CheckAxioms.lean) trace
`Svr.Compose.inline_and_simplify` through the public theorem and the
private helper. The earlier `ProofBook.eval_subst` remains in the
comparison suite and is excluded from this execution proof.

```sh
lake build svr-proof TransformProof ComposeBook
cargo build --locked -p svr-proof -p svr-examples
lake env python3 scripts/styles.py variables
```

`Svr.Substitution.correct` proves that for every legal request, normal
result and environment ρ, evaluating the input in ρ updated at the slot
with the value of the replacement in **the old ρ** equals evaluating
the returned tree in ρ. The output satisfies the machine bounds.
The build checks actual references to the Rust theorem, source link and
execution refinement, and audits the resulting transitive axioms.

## Combining calls

The checker writes three ordinary arithmetic [goals](../Svr/Transform/Goals.lean)
under universally quantified environments. Each left side uses a local
integer, encoded as an application of a lambda. The search tool chooses
a fresh slot for this binder, reifies the free indices separately, runs
`substitute`, then runs `simplify` on the actual intermediate tree.
The initializer may mention the chosen slot in its original environment.

```sh
lake build
cargo build --locked -p svr-search
lake env python3 scripts/compose.py
lake env python3 scripts/compose.py --replay-only
lake exe svr-check compose . proofs/composition/copy.claim.json proofs/composition/copy.compose.json
```

[The continuation](../Svr/Transform/Interface.lean) is valid for every
intermediate and output satisfying the two contracts. `use_both` specializes
it to the two computations. [The checker](../Svr/Transform/Replay.lean)
uses explicit references to both implementation theorems. The result
`Verified claim receipt` contains the permissions, **syntactic** equality to
the original claim target, input bounds, both execution equations and the
original `Claim.holds` proposition. [The installed proof](../ComposeBook.lean)
also proves a bidirectional correspondence with the original quantified
integer statement. No execution record is an assumption of that theorem.

The fresh-process suite checks the 339, 227 and 172 byte receipts for repeated
use, capture avoidance and a dead binding respectively. It tests eighteen
rejections, including omissions of either theorem in the import environment.
An intermediate padded with zero reaches the correct final result but fails
the first equation. An extra identity application around the original
proposition preserves its truth but fails the syntax link. The Lean module
checks these last two facts and repeats the rejection tests directly at
the kernel boundary, bypassing all executable diagnostics.
