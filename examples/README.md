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
| [Getting started](getting-started) | Ordinary functions, [inline verification conditions](getting-started/examples/inline.rs), [models](getting-started/examples/counter.rs), [associated laws](getting-started/examples/ordered.rs) and [calls](getting-started/examples/peak.rs) |
| [Borrowing](borrowing/src) | The same client with safe and raw-pointer implementations of a returned borrow |
| [Contracts](contracts/src/selectors.rs) | Trait methods forwarding to verified functions in local dependencies |
| [Proof mode](proof-mode) | [Spatial proofs](proof-mode/src/lib.rs) for framing, restoration and reborrowing, plus [inline field calls](proof-mode/examples/fields.rs) |
| [Proofs](proofs/src) | Proof functions, explicit derivations and structural induction in the standard profile |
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

The [expression transformation experiment](../experiments/expression-transforms)
has its own source semantics and test suite. Its results are tracked separately
from Rust CFG verification.
