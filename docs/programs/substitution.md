# Substitution in an actual Rust visitor

The [runtime](../../experiments/expression-transforms/programs/substitution/src/lib.rs) takes ownership of its input,
a 64-bit slot and a shared reference to the replacement. The replacement
may itself contain the slot. Each matching leaf is copied once. There is
no recursive call on the replacement. [Rust tests](../../experiments/expression-transforms/tests/substitution.rs)
exercise both bounds, a missing slot, repeated leaves and a self-reference.

```sh
cargo test --manifest-path experiments/Cargo.toml --locked -p transforms-tests --test substitution
cargo xtask extract
lake -d experiments/expression-transforms build TransformProof
```

[The compiler driver](compiler.md) uses Cargo's selected dependencies,
checks the typed entry and resolves each recursive call, slot, shared
argument and clone method in HIR. The [projector](../../tests/differential/compiler/driver/src/trees.rs)
emits a program containing the guard, actions, constructors and operands.
Each branch takes its effect from that program. The source renderer and
evaluator share the same data. The [source theorem](../../experiments/expression-transforms/lean/Transforms/Substitution/Source.lean)
requires byte equality including the crate root and qualified import.
The implementation theorem also requires the linked expression declaration
and its runtime crate root.

[Execution](../../experiments/expression-transforms/lean/Transforms/Substitution/Execute.lean) reuses the owned store, moves,
binary construction, left-to-right faults and recursive calls of the first
visitor. Cloning the immutable replacement traverses its tree into fresh
owned boxes. The model abstracts unobservable addresses, allocation failure
and machine stack size. It assumes a valid live shared reference, the
standard derived Clone semantics and the source-to-machine boundary in
[runtime.md](runtime.md). The typed projection guards the frontend experimentally.
The proof concerns the source semantics.

[Refinement](../../experiments/expression-transforms/lean/Transforms/Substitution/Refinement.lean) characterizes **every** depth
budget, including the clone traversal. If a leaf matches, its cost is one
plus the height of the replacement. If the slot never occurs, depth is
independent of that height. This implies determinism, termination under
sufficient fuel and absence of invalid moves. The wrong guard and a
double-move mutation have explicit counterexamples.

## Agreement on variables

The [Rust proof](../../examples/laws/src/substitution_law.rs) splits the
mathematical argument at the variable case. Its private lemma
`eval_with` takes a pointwise premise

```rust
variables: fn(i: Nat) -> proof!(eval(s(i), env) == mapped(i))
```

and proves `eval(subst(s, e), env) == eval(e, mapped)` by induction.
The variable branch uses `variables(i)`. An addition or multiplication
passes the very same premise on to **both** smaller trees. The public
theorem supplies the function `|i| eval(s(i), env)` and proves the
premise by beta conversion.

[The profile](../../examples/laws/lean/Laws/Transform/Law.lean) authorizes the constructor
equations, induction, cut and equality transitivity.
[The source checks](../../tests/integration/laws/books.py) regenerate the
[program](../../experiments/expression-transforms/proofs/substitution_law/program.json) and its
[canonical evidence](../../experiments/expression-transforms/proofs/substitution_law/proof.rs). The public
theorem cannot refer to a private helper before that helper is checked.
Removing the variable equation also prevents review.

[The link](../../experiments/expression-transforms/proofs/substitution_law/TransformProof.lean) supplies an independent Lean type for
the public theorem and specializes it to the one-slot replacement.
[Dependency checks](../../tests/lean/CheckAxioms.lean) trace
`Transforms.Compose.inline_and_simplify` through the public theorem and the
private helper.

```sh
lake -d examples/laws build laws-proof
lake -d experiments/expression-transforms build TransformProof ComposeBook
cargo build --locked -p alaya
cargo build --manifest-path examples/laws/Cargo.toml --locked
lake -d tests env python3 -m tests.integration.laws.books
```

`Transforms.Substitution.correct` proves that for every legal request, normal
result and environment ρ, evaluating the input in ρ updated at the slot
with the value of the replacement in **the old ρ** equals evaluating
the returned tree in ρ. The output satisfies the machine bounds.
The build checks actual references to the Rust theorem, source link and
execution refinement, and audits the resulting transitive axioms.

## Combining calls

The checker writes three ordinary arithmetic [goals](../../experiments/expression-transforms/lean/Transforms/Compose/Goals.lean)
under universally quantified environments. Each left side uses a local
integer, encoded as an application of a lambda. The search tool chooses
a fresh slot for this binder, reifies the free indices separately, runs
`substitute`, then runs `simplify` on the actual intermediate tree.
The initializer may mention the chosen slot in its original environment.

```sh
lake -d experiments/expression-transforms build svr-check TransformProof Transforms.Runtime.Correct
cargo build --manifest-path experiments/Cargo.toml --locked -p expression-search
lake -d experiments/expression-transforms env python3 experiments/expression-transforms/tests/compose.py
lake -d experiments/expression-transforms env python3 experiments/expression-transforms/tests/compose.py --replay-only
lake -d experiments/expression-transforms exe svr-check compose experiments/expression-transforms experiments/expression-transforms/proofs/composition/copy.claim.json experiments/expression-transforms/proofs/composition/copy.compose.json
```

[The continuation](../../experiments/expression-transforms/lean/Transforms/Substitution/Interface.lean) is valid for every
intermediate and output satisfying the two contracts. `use_both` specializes
it to the two computations. [The checker](../../experiments/expression-transforms/lean/Transforms/Compose/Replay.lean)
uses explicit references to both implementation theorems. The result
`Verified claim receipt` contains the permissions, **syntactic** equality to
the original claim target, input bounds, both execution equations and the
original `Claim.holds` proposition. [The installed proof](../../experiments/expression-transforms/proofs/composition/ComposeBook.lean)
also proves a bidirectional correspondence with the original quantified
integer statement. No execution record is an assumption of that theorem.

The fresh-process suite checks receipts for repeated use, capture avoidance
and a dead binding. It tests rejections, including omissions of either theorem in the import environment.
An intermediate padded with zero reaches the correct final result but fails
the first equation. An extra identity application around the original
proposition preserves its truth but fails the syntax link. The Lean module
checks these last two facts and repeats the rejection tests directly at
the kernel boundary, bypassing all executable diagnostics.
