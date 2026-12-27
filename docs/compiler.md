# Checking Rust with cargo alaya

Use [rustup](https://rustup.rs/) and [Elan](https://lean-lang.org/install/).
The [toolchain file](../rust-toolchain.toml) pins nightly-2026-12-17,
`rustc-dev` and LLVM for the entire Rust workspace. The driver and every
crate in the selected build must agree on rustc's metadata format.

```sh
cargo alaya
cargo alaya -p proofs -p laws --lib --locked
cargo alaya -p proofs --example definitions --no-search
cargo alaya -p laws --module addition --no-search
cargo alaya inspect -p contracts --lib -F borrowing/raw
cargo alaya --workspace --all-targets --all-features
```

The [local alias](../.cargo/config.toml) builds the command from this
checkout. It works at the root, under `svr/` and in a workspace package.
Use `cargo alaya --help` for an overview, `cargo alaya help check` for
Cargo options and `cargo alaya -vV` for the toolchain versions.

## Choose what to check

`cargo alaya` is shorthand for `cargo alaya check`.
[Cargo check](https://doc.rust-lang.org/cargo/commands/cargo-check.html)
selects packages, targets, features and the build profile. At the root,
[default-members](../Cargo.toml) includes the pure and program proof
examples, visitors, contracts and borrowing. In a member directory
Cargo selects that package by default. Adding `--locked`, changing the
order of flags or spelling `-p` as `--package` keeps the same checks.

| Goal | Command |
| --- | --- |
| Check the current pure examples without a solver | `cargo alaya -p proofs --no-search` |
| Check Rust functions with `#[spec]` | `cargo alaya -p pure --deny-unverified` |
| Check an integer model and its caller | `cargo alaya -p pure --example counter --no-search` |
| Check an example and its library calls | `cargo alaya -p pure --example peak --no-search` |
| Publish proof interfaces | `cargo alaya build -p proofs --lib` |
| Check the five default SVR modules, or add the cast-based typing proof | `cargo alaya -p laws` or `cargo alaya -p laws -F comparison` |
| Replay just the [addition proof](../examples/laws/src/smart_add.rs) | `cargo alaya -p laws --module addition --no-search` |
| Compare the selected models and trait calls with their reviewed inputs | `cargo alaya extract -p contracts --lib` |
| Check the provider and both client targets | `cargo alaya -p limits -p limit-client -F proofs` |
| Check only the fully explicit client after `cargo alaya build -p limits --lib -F proofs` | `cargo alaya -p limit-client --bin limits-client -F proofs --no-search` |
| Inspect active Rust inputs without invoking Lean | `cargo alaya inspect -p laws --lib` |
| Compare the safe and raw configurations and the independent Rust serializer | `cargo alaya extract` |
| Run [acceptance groups](testing.md) | `cargo alaya verify` or `cargo alaya verify compiler` |

Repeat `-p` or combine `--workspace` with `--exclude`. Use `--lib`,
`--bin NAME`, `--example NAME` or `--test NAME` to narrow the selection.
A dependency can compile without becoming a verification target.
For [pure calls](programs/pure.md#call-a-workspace-library) the driver
also checks reachable workspace callees as part of the selected client.
With `--keep-going`, Cargo builds the independent targets it can.
Once compilation succeeds, a proof failure leaves other selected
targets eligible for verification. A shared provider error is reported
once per Cargo configuration, including when both a program and a proof
depend on it. The command still reports failure.
The [limits crates](programs/cross-crate.md) have an optional `proofs`
feature. Without it, Cargo checks the runtime code alone. The command
reports when no proof or interpreted contract is active. Use `--module`
when a particular module must be present.

## Check, publish and review

Both `check` and `build` replay the edited modules selected by rustc.
`build` also publishes [replayable interfaces](modules.md) for dependents
and [checked programs](programs/pure.md) for replay in Lean. It rejects
unverified model or trait declarations. [Integer newtypes](programs/models.md#expose-a-private-integer-field)
have a built-in interpretation. A declaration alone still supplies no
proof or function check. Use `--deny-unverified`
on `check` to apply the same strictness. It also rejects an empty selection.
`--module` explicitly limits verification to one proof module.

The [acceptance suite](testing.md) separately compares the experiments
against frozen inputs, checks independent native statements and exercises
counterexamples. `cargo alaya extract` runs the program extraction comparisons
without the Lean suite. With Cargo selectors it compares the requested
reviewed target. These checks are specific to the Alaya repository.

## Work on one proof

Use `--module` to replay one active proof while editing. The compiler
still checks all selected Rust targets. The path can be a unique suffix
such as `addition`, a local path such as `crate::transport::lambda` or
the full path `laws::transport::lambda`. With `-F comparison` two modules
are called `lambda`. Ambiguous or inactive selections fail. Use the
full name or narrow the Cargo targets. Omit `--module` to check
all active modules in the selected targets.

`--no-search` disables solver calls for proof holes. Type inference,
method resolution, definition expansion and Lean checking still run.
For example, `ab.trans(bc)` can be replayed directly. An `auto()` that
requests evidence in a selected proof fails at the unresolved step, even if
a cached answer exists. [Imported proofs](modules.md#what-survives-the-boundary)
can supply existing solver answers for Lean to check. [The tree example](../examples/laws/src/trees.rs) contains
such a step. With search enabled, Lean plans the obligations and checks
the solver's answers. See [the proof guide](language.md). The flag controls
proof-language search. Verification of pure MIR always checks its arithmetic
conditions, including bounds on intermediate results.

## Read a compiler report

`inspect` writes one JSON object to stdout. Its `targets` array has the
same shape for one or many targets. Each entry records the Cargo
`package_id`, `manifest_path`, `target`, `platform`, `profile` and `features`, the rustc
`crate` name and whether it is a `test` build. The same library can
have different modules under `cfg(test)`. `inspect` shows both builds.
`check` replays identical inputs once.

```sh
cargo alaya inspect -p proofs --all-targets -q |
  jq '.targets[] | [.target.name, .test, [.books[].item]]'
```

For `check`, progress goes to stderr. `-q` silences progress.
`--message-format=json` streams [Cargo messages](https://doc.rust-lang.org/cargo/reference/external-tools.html#json-messages).
Target-specific proof failures use `compiler-message`. When the captured
proof line matches its source, the [diagnostic span](https://doc.rust-lang.org/rustc/json.html)
identifies the token by file, line, column and byte range. For a nested
`auto()` the elaborator retains each gap's position in proof order.
These positions are local to diagnostics and leave the serialized proof
unchanged. If a client replays a broken workspace proof, the diagnostic uses
the package, file and proof expression of the provider. This also works for
a library used by `#[using]`. File snapshots cannot supply workspace spans.
The command leaves the span empty when expansion changed the line.
A single `build-finished` reports the final result, including Lean failures.
A failed check exits with status 101.

## A separate Cargo target

For a library next to this checkout, copy `rust-toolchain.toml` to the
library's workspace root and add one dependency.

```toml
[dependencies]
alaya = { path = "../Alaya/crates/alaya" }
```

Place the [sample module](../README.md#try-a-proof) alongside ordinary
Rust items or other proof modules. Cargo selects modules through `mod`,
`include!` and `cfg`. Run this from the Alaya checkout.

```sh
cargo alaya --manifest-path ../example/Cargo.toml --lib --no-search
```

To run `cargo alaya` from that workspace, install the command from the
Alaya checkout. Keep the checkout available for the Lean verifier.

```sh
cargo install --locked --path crates/cargo-alaya
cd ../example
cargo alaya --lib --no-search
```

The installed command uses the Cargo and rustc from the nightly that
built it. It sets the toolchain for its subprocesses only. Reinstall the
command after changing the pin. Set `ALAYA_HOME` to the Alaya checkout
if its location changes.

The target must build with the pinned compiler. Pass `--locked` to forbid
lockfile changes or `--frozen` for a locked, offline Cargo build. The driver
reads the source descriptor embedded in the compiled module. Ordinary
targets use the standard Alaya profile. See the [module guide](modules.md)
to select a project-owned interpretation or import an interface.
Use `inspect` with the same target to see its resolved model types,
ownership implementations and trait members. Add `#[spec]` and at least
one `#[ensures(...)]` to [verify a pure function](programs/pure.md) in
any Cargo package. Adjacent unannotated functions receive no guarantee.
Programs with resources need their own interpretation and execution proof.
The [program adapters](programs/compiler.md) cover the SVR experiments.

## Compiler boundary

The [subcommand](../crates/cargo-alaya/src/command.rs) requests a
[Cargo unit graph](https://doc.rust-lang.org/cargo/reference/unstable.html#unit-graph)
to identify root units. This plan does no compilation. The pinned
nightly distinguishes library and test roots in the build graph.
The [driver](../crates/cargo-alaya/src/targets.rs) runs as Cargo's
[workspace wrapper](https://doc.rust-lang.org/cargo/reference/environment-variables.html)
during `cargo check`. It records each target's report request in rustc's
dependency information. A fresh request rechecks that unit, including
when it was previously a dependency. Cargo retains its normal caches.

The [HIR reader](../crates/cargo-alaya/src/main.rs) sees the actual
edition, features, module graph and external crates. It collects expanded
descriptors in
[`after_analysis`](https://doc.rust-lang.org/nightly/nightly-rustc/rustc_driver_impl/trait.Callbacks.html).
The report separates proof modules (`books`), mathematical definitions
and goal descriptors (`math`), model or trait implementations
(`declarations`) and pure functions (`functions`). `function_sites` maps
those functions to their source spans for diagnostics.

A raw report uses local slots for calls in the current crate. External
calls carry rustc's `DefPathHash`. `function_ids` records the functions
in slot order and `math_ids` identifies the mathematical declarations.
`external_functions` supplies the resolved paths of referenced functions,
including `#[logic]` predicates used in program contracts.
When a callee is missing, the driver asks for it in a further pass over
the same Cargo selection, including any local helpers it calls.
A crate name identifies candidate Cargo units. A definition must match
the complete rustc identity in the final pass before its body can be
linked. The driver ignores previously published program files and
replaces the identities with checked dependency slots for Lean replay.
`inspect` reports only the original selection. `--module` follows proof
imports from the chosen module and skips lowering unrelated MIR.

A proof descriptor captures the module body. It preserves the
source text when it matches rustc's tokens, including line positions
used by the checker. Macro-generated bodies can use the expanded tokens
instead. Surrounding Rust items stay out of the proof parser. Only modules present in
that build are visible. Two modules with the same short name in different
scopes retain their distinct Rust identities.

For [mathematical imports](language.md#name-a-predicate), the driver
follows the resolved function identities in `definitions(...)` and
[reconstructs the bodies](../crates/cargo-alaya/src/definitions.rs)
without calling the target's descriptor factories. Direct replay supports
local `#[logic]` definitions using the standard catalog. A module lists
all dependencies in order. The same list goes to Lean for planning and
replay. A [cross-crate client](programs/cross-crate.md) uses the checked
public interface of its provider.

Rust parses the host language. [Procedural macros](https://doc.rust-lang.org/reference/procedural-macros.html)
preserve ghost declarations that have no executable body. Alaya elaborates
the mathematical terms against a verifier-selected catalog. This last
step still uses Rust syntax trees from `syn`, including for extracted
modules. A compiler callback cannot make arbitrary new tokens outside
an attribute or macro legal Rust.

The [SVR hooks](programs/compiler.md) read concrete Rust types,
trait instances and MIR. Rust contributes candidate declarations and
link information. The [Lean checker](../Alaya/Language) fixes the
logical meaning, rules and permissions. Theorems about SVR's source
semantics do not constitute a compiler correctness proof.
