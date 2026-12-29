# Rust examples

Run [`cargo alaya`](../docs/compiler.md) from the checkout. The examples
use the same public [`alaya` crate](../crates/alaya) as a downstream project.

## Write proofs

Start with [proofs](proofs/src/values.rs). The functions return proof
values and can pass on an existential without opening it. Continue with
[named predicates](proofs/examples/definitions.rs), [method calls](proofs/src/steps.rs),
[higher-order lemmas](proofs/src/functions.rs)
and [structural induction](proofs/src/structural.rs).

```sh
cargo alaya -p proofs
cargo alaya -p proofs --example definitions --no-search
cargo alaya -p laws --module addition --no-search
```

For larger examples, [laws](laws/src) proves facts about expression
visitors, trees and typing. [Strategies](../validation/producers/strategies/src) builds proof
certificates directly in Rust.

## Publish a logic library

[Search tree](search-tree) has its own Cargo workspace and Lean interpretation.
One crate proves that insertion preserves order. A second imports that theorem.
Read the [module guide](../docs/modules.md) for the interface format.

```sh
cargo alaya build --manifest-path examples/search-tree/Cargo.toml --workspace --no-search
```

## Describe an implementation

[Expressions](expressions/src) puts the executable and its type model
in the same crate. The model is a feature, so the visitor can run by
itself. [Contracts](contracts/src/selectors.rs) shows two selectors with
one trait and two different traits implemented by the same Rust type.

```sh
cargo alaya inspect -p expressions --lib --features spec
cargo alaya inspect -p contracts --lib
cargo alaya extract -p contracts --lib
```

## Verify a program

[Ordinary functions with inline proofs](pure/examples/inline.rs) demonstrate
default safety verification, local assertions and reborrowing. Run
`cargo alaya -p pure --example inline --deny-unverified` to check every body.

[Pure functions](pure/src/lib.rs) cover integers, booleans, tuples,
fieldless enums and calls. Run `cargo alaya -p pure` to check the current
MIR and `cargo alaya build -p pure` to [export the program](../docs/programs/pure.md).

[Borrowing](borrowing/src) swaps safe and raw providers under one
client. [Substitution](substitution/src) and [expression search](../validation/producers/expression-search/src)
use the same expression datatype. [Limits](limits/src) exports laws to
a [separately checked client](limit-client/src). The
[program verification library](../Svr) supplies their execution models.

```sh
cargo alaya
cargo alaya build -p limits --lib -F proofs
cargo alaya -p limit-client --example direct -F proofs --no-search
cargo alaya verify links
```

[Architecture](../docs/architecture.md) · [Proof language](../docs/language.md) · [Models and contracts](../docs/programs/models.md)
