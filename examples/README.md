# Verify a Rust project

Run `cargo alaya` from a package directory. The local Cargo aliases point to
the same [public plugin](../crates/cargo-alaya) used from the repository root.
Each project depends only on the public Rust API and its own program libraries.
A project that needs a mathematical interpretation owns its Lean code.

From the repository root, try one of these commands.

```sh
cargo alaya --manifest-path examples/getting-started/Cargo.toml --all-targets --deny-unverified
cargo alaya --manifest-path examples/borrowing/Cargo.toml --lib --features raw --deny-unverified
cargo alaya --manifest-path examples/contracts/Cargo.toml --lib --deny-unverified
cargo alaya --manifest-path examples/proofs/Cargo.toml --example definitions --no-search
cargo alaya build --manifest-path examples/proof-mode/Cargo.toml --all-targets --no-search --deny-unverified --locked
cargo alaya --manifest-path examples/laws/Cargo.toml --module addition --no-search
cargo alaya build --manifest-path examples/limits/Cargo.toml --workspace --all-features --all-targets
cargo alaya build --manifest-path examples/search-tree/Cargo.toml --workspace --no-search
```

| Project | What to look at |
| --- | --- |
| [Getting started](getting-started) | Ordinary functions, [partial and total correctness](getting-started/examples/correctness.rs), [recursive calls](getting-started/examples/recursion.rs), [inline verification conditions](getting-started/examples/inline.rs), [models](getting-started/examples/counter.rs), [associated laws](getting-started/examples/ordered.rs) and [calls](getting-started/examples/peak.rs) |
| [Borrowing](borrowing/src) | The same client with safe and raw-pointer implementations of a returned borrow |
| [Contracts](contracts/src/selectors.rs) | Trait methods forwarding to verified functions in local dependencies |
| [Proof mode](proof-mode) | [Spatial proofs](proof-mode/src/lib.rs) for framing, restoration and reborrowing, [inline field calls](proof-mode/examples/fields.rs) and a [spatial loop invariant](proof-mode/examples/transfer.rs) |
| [User predicates](proof-mode/examples) | [A long-running service](proof-mode/examples/serve.rs), [segment induction](proof-mode/examples/segments.rs), [in-place reversal](proof-mode/examples/reverse.rs), [abstract operations](proof-mode/examples/operations.rs), [a framed exchange](proof-mode/examples/replace.rs) and [shared slice arguments](proof-mode/examples/shared_slices.rs) |
| [Ownership](proof-mode/examples/owned.rs) | Reverse existing boxed nodes, [borrow the first element](proof-mode/examples/first_mut.rs) and restore the list after an update |
| [Allocation and cleanup](proof-mode/examples/mini_vec.rs) | Grow a buffer, access its initialized prefix and destroy partially moved values on normal and exceptional exits |
| [Stateful callbacks](getting-started/examples/captures.rs) | Check captures on return, then [map between slices](proof-mode/examples/map_into.rs) using a generic `FnMut` contract |
| [Atomic operations](getting-started/examples/atomics.rs) | Verify individual atomic calls with Cargo. The [separate Lean checks](../tests/differential/programs/Atomics.lean) compose two threads under arbitrary scheduling |
| [Proofs](proofs/src) | Proof functions, structural induction and [two judgments](proofs/examples/judgments.rs) in the standard profile |
| [Laws](laws) | Project-owned [logic environments](laws/lean/Laws/Main.lean) for expressions, typing and trees |
| [Limits](limits) | A [provider](limits/provider) and a [client](limits/client) in a separate Cargo workspace |
| [Search tree](search-tree) | A library and a client using [their own interpretation](search-tree/TreeOrder.lean) |

## Check every example

From the repository root run `cargo xtask test-examples`. The
[runner](../tests/integration/examples/verify.py) discovers Cargo workspaces,
checks every target with all features, then checks configurable packages
with their default features. Every selected target must report a verified
body or a checked theorem. The [guide tests](../tests/integration/examples/guides.py)
also check Rust snippets from the documentation in a fresh workspace.

To add an example, add its Cargo package to [the example workspace](Cargo.toml)
or give it an independent workspace and lockfile. The runner discovers it
without changes to the verifier. To use an installed plugin outside this
checkout, omit the checkout's `.cargo/config.toml` aliases and adjust local
dependency paths, including the Lake dependency for a custom interpretation.
