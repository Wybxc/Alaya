# Rust examples

Run `cargo alaya` in a package directory such as [pure/](pure) to check
its default targets. From the repository root, select a package with
`-p` and include its additional targets with `--all-targets`.

```sh
cargo alaya -p pure --all-targets --deny-unverified
```

To check the complete set across both workspaces, run the repository suite.

```sh
cargo alaya verify examples
```

The [runner](../validation/scripts/examples.py) discovers Cargo packages
under this directory, including the separate search-tree workspace. It
uses `cargo alaya check --all-targets --deny-unverified --locked` with all
features, then checks configurable packages with their defaults. Each
selected target must contain at least one verified Rust body or checked
theorem. Adding a Cargo example requires no change to the verifier.

The [public plugin](../crates/cargo-alaya) checks ordinary programs with
the standard checker. A project can select a mathematical interpretation
in its manifest. For example, [laws](laws/Cargo.toml) uses the repository's
[proof profiles](../validation/README.md#which-checker-runs), while
[search-tree](search-tree/Cargo.toml) supplies [its own](search-tree/TreeOrder.lean).

The same command runs the [guide tests](../validation/tests/guides.py)
in a fresh Cargo workspace with the standard proof profile and `--no-search`.
It reports those temporary targets separately.

## Check executable Rust

[Pure functions](pure/src/lib.rs) cover integers, booleans, tuples, enums
and calls. [Inline proofs](pure/examples/inline.rs) see the verification
condition at the current statement. The [borrow providers](borrowing/src)
specify the returned field in Rust. The [trait methods](contracts/src/selectors.rs)
must satisfy the contracts on their respective traits.

```sh
cargo alaya -p pure --example inline --deny-unverified
cargo alaya -p pure --example scaled --no-search
cargo alaya -p borrowing --lib --deny-unverified
cargo alaya -p borrowing --lib --features raw --deny-unverified
cargo alaya -p contracts --lib --deny-unverified
```

## Write mathematical proofs

Start with [proof values](proofs/src/values.rs), [named predicates](proofs/examples/definitions.rs),
[method calls](proofs/src/steps.rs), [higher-order lemmas](proofs/src/functions.rs)
and [structural induction](proofs/src/structural.rs). [Laws](laws/src)
contains proofs about expression visitors, trees and typing.

```sh
cargo alaya -p proofs --deny-unverified
cargo alaya -p proofs --example definitions --no-search
cargo alaya -p laws --module addition --no-search
```

## Link packages

[Limits](limits/src) exports laws to a [client](limit-client/src).
The explicit proof can reuse the provider's checked archive with search
disabled. [Search tree](search-tree) has its own Cargo workspace and Lean
interpretation.

```sh
cargo alaya build -p limits --lib -F proofs
cargo alaya -p limit-client --example direct -F proofs --no-search
cargo alaya build --manifest-path examples/search-tree/Cargo.toml --workspace --no-search
```

## Related validation work

[Proof producers](../validation/producers), [exporters and solvers](../validation/tools)
and [integration tests](../validation/tests) live outside the verified packages.
The recursive [simplifier](../validation/programs/expressions/src) and
[substitution visitor](../validation/programs/substitution/src) currently have
dedicated source-linked ownership semantics. `cargo alaya verify examples` also
checks these programs against their models and builds their correctness
proofs. They are reported separately from CFG verification.

[Architecture](../docs/architecture.md) · [Language](../docs/language.md) · [Cargo guide](../docs/compiler.md)
