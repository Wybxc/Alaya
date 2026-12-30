# Checking Rust with cargo alaya

Use [rustup](https://rustup.rs/) and [Elan](https://lean-lang.org/install/).
The [toolchain file](../rust-toolchain.toml) pins nightly-2026-12-17,
`rustc-dev` and LLVM for the entire Rust workspace. The driver and every
crate in the selected build must agree on rustc's metadata format.

```sh
cargo alaya --manifest-path examples/proofs/Cargo.toml --example definitions --no-search
cargo alaya --manifest-path examples/laws/Cargo.toml --module addition --no-search
cargo alaya inspect --manifest-path examples/contracts/Cargo.toml --lib -F raw
cargo alaya --manifest-path examples/limits/Cargo.toml --workspace --all-targets --all-features
```

The [local alias](../.cargo/config.toml) invokes [`cargo-alaya`](../crates/cargo-alaya)
directly. The installed plugin and the checkout expose the same commands.
`cargo xtask` runs the [development checks](testing.md).
Use `cargo alaya --help` for an overview, `cargo alaya help check` for
Cargo options and `cargo alaya -vV` for the toolchain versions.

## Choose what to check

`cargo alaya` is shorthand for `cargo alaya check`.
[Cargo check](https://doc.rust-lang.org/cargo/commands/cargo-check.html)
selects packages, targets, features and the build profile. The [root workspace](../Cargo.toml)
contains only tool crates. Select a downstream manifest as above, or run
the command from a package directory. In a member directory
Cargo selects that package by default. Adding `--locked`, changing the
order of flags or spelling `-p` as `--package` keeps the same checks.

| Goal | Command |
| --- | --- |
| Check the current pure examples without a solver | `cargo alaya --manifest-path examples/proofs/Cargo.toml --no-search` |
| Check Rust functions with or without clauses | `cargo alaya --manifest-path examples/getting-started/Cargo.toml --lib --deny-unverified` |
| Check inline proof blocks | `cargo alaya --manifest-path examples/getting-started/Cargo.toml --example inline --deny-unverified` |
| Verify mutable loans in the active build | `cargo alaya --manifest-path examples/borrowing/Cargo.toml --lib --deny-unverified` |
| Check an integer model and its caller | `cargo alaya --manifest-path examples/getting-started/Cargo.toml --example counter --no-search` |
| Check an example and its library calls | `cargo alaya --manifest-path examples/getting-started/Cargo.toml --example peak --no-search` |
| Publish proof interfaces | `cargo alaya build --manifest-path examples/proofs/Cargo.toml --lib` |
| Check the six default laws modules, or add the cast-based typing proof | `cargo alaya --manifest-path examples/laws/Cargo.toml` or `cargo alaya --manifest-path examples/laws/Cargo.toml -F comparison` |
| Replay just the [addition proof](../examples/laws/src/smart_add.rs) | `cargo alaya --manifest-path examples/laws/Cargo.toml --module addition --no-search` |
| Compare the selector methods with their reviewed inputs | `cargo run --manifest-path tests/Cargo.toml --locked -p compiler-probe -- contracts` |
| Check the provider and both client targets | `cargo alaya --manifest-path examples/limits/Cargo.toml --workspace --all-targets --all-features` |
| Check only the fully explicit client after `cargo alaya build --manifest-path examples/limits/provider/Cargo.toml --lib -F proofs` | `cargo alaya --manifest-path examples/limits/client/Cargo.toml --example direct -F proofs --no-search` |
| Inspect active Rust inputs without invoking Lean | `cargo alaya inspect --manifest-path examples/laws/Cargo.toml --lib` |
| Compare the safe and raw configurations and the independent Rust serializer | `cargo xtask extract` |
| Run [acceptance groups](testing.md) | `cargo xtask test` or `cargo xtask test compiler` |

Repeat `-p` or combine `--workspace` with `--exclude`. Use `--lib`,
`--bin NAME`, `--example NAME` or `--test NAME` to narrow the selection.
A dependency can compile without becoming a verification target.
For [pure calls](programs/pure.md#call-a-workspace-library) the driver
also checks reachable functions in local Cargo dependencies, including
path dependencies in a different workspace.
With `--keep-going`, Cargo builds the independent targets it can.
After a function fails verification, SVR marks its transitive callers
unproved and continues checking independent functions in the same target
and other selected targets. A shared provider error is reported once per
Cargo configuration, including when both a program and a proof depend on
it. The command still fails. A failed build does not publish partial results.
The [limits crates](programs/cross-crate.md) have an optional `proofs`
feature. Without it, SVR still checks supported runtime bodies. The command
reports when no checkable function or proof is active. Use `--module`
when a particular module must be present.

## Check, publish and review

Both `check` and `build` replay the edited modules selected by rustc.
The driver collects executable functions and methods by default. A contract
or a `proof!` block is optional. A failed obligation stops verification.
An unsupported unannotated body is reported without a guarantee. For large
targets the terminal shows three examples and a count. Use `-v` or
`--message-format=json` for every function. A body with clauses or a
proof block must be supported. For a strict coverage
check, add `--deny-unverified`. `build` applies the same strict checks.

`build` also publishes [replayable interfaces](modules.md) for dependents
and [checked programs](programs/pure.md) for replay in Lean. It rejects
unverified model or trait declarations. [Integer newtypes](programs/models.md#expose-a-private-integer-field)
have a built-in interpretation. [Method contracts](programs/models.md)
are checked on each resolved implementation. A declaration alone supplies no
proof or function check. Strict checks also reject an empty selection.
`--module` explicitly limits verification to one proof module.

The [acceptance suite](testing.md) separately compares compiler observations
against frozen inputs, checks independent native statements and exercises
counterexamples. `cargo xtask extract` runs the
[compiler comparisons](programs/compiler.md) without Lean. These checks
belong to the test package.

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
proof-language search. The program verifier always checks arithmetic VCs, including
bounds on intermediate results. Inline `auto()` uses this local Lean tactic.

## Read a compiler report

`inspect` writes one JSON object to stdout. Its `targets` array has the
same shape for one or many targets. Each entry records the Cargo
`package_id`, `manifest_path`, `target`, `platform`, `profile` and `features`, the rustc
`crate` name and whether it is a `test` build. The same library can
have different modules under `cfg(test)`. `inspect` shows both builds.
`check` replays identical inputs once.

```sh
cargo alaya inspect --manifest-path examples/proofs/Cargo.toml --all-targets -q |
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
For verified and rejected functions, `svr-function` events carry `name`,
`status` and diagnostic details. `Verified` records safety or an explicit
contract. `Unsupported` reports a missing interpretation, `Unproved` an
open goal, and `Failed` a verification error. `inspect` only collects
obligations and can report `Pending` before verification runs.
An `alaya-proof` event names the checked module and theorems.
A `svr-client-replay` event names a caller whose proof the kernel rechecked
from stored data. It always accompanies a fresh function verification.
Successful publication emits `alaya-artifact`, `alaya-clients` and, when
available, `alaya-client-proofs` events with the corresponding filenames.
A single `build-finished` reports the final result, including Lean failures.
A failed check exits with status 101.

## A separate Cargo target

For a library next to this checkout, copy `rust-toolchain.toml` to the
library's workspace root. A plain library can be checked immediately.
Add this dependency to use proof macros or contracts.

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
ownership implementations and trait members. To [verify a Rust
function](programs/pure.md), write its body and optionally state
requirements, guarantees and inline proofs. The [compiler tests](programs/compiler.md)
compare these observations with separately reviewed data.

## Compiler boundary

The [subcommand](../crates/cargo-alaya/src/command.rs) requests a
[Cargo unit graph](https://doc.rust-lang.org/cargo/reference/unstable.html#unit-graph)
to identify root units. This plan does no compilation. The pinned
nightly distinguishes library and test roots in the build graph.
The [driver](../crates/cargo-alaya/src/targets.rs) runs as Cargo's
[workspace wrapper](https://doc.rust-lang.org/cargo/reference/environment-variables.html)
during `cargo check`. It records each target's report request in rustc's
dependency information. A fresh request rechecks that unit, including
when it was previously a dependency. For selected program units the
[callback](../crates/svr-rustc/src/borrowck.rs) disables incremental
query reuse so that even a warm build captures the current loan facts.

When the selected client needs a local path dependency outside its workspace,
Cargo's workspace wrapper cannot observe that dependency. The driver runs
another pass using a compiler wrapper and a separate build cache under
`target/alaya/dependencies`. Only requested units emit reports. The driver
uses the final pass for both callers and callees. The dependency's own
manifest supplies its logic configuration for imported proof modules.

The [HIR reader](../crates/svr-rustc/src/hir.rs) sees the actual
edition, features, module graph and external crates. It collects expanded
descriptors in
[`after_analysis`](https://doc.rust-lang.org/nightly/nightly-rustc/rustc_driver_impl/trait.Callbacks.html).
The report separates proof modules (`books`), mathematical definitions
and goal descriptors (`math`), model or trait implementations
(`declarations`), coverage (`obligations`) and candidate executable
bodies (`functions`). `function_sites` and `proof_sites` map these to source
locations. Each function carries normal control-flow blocks, arguments,
locals, borrow facts and a separate proof table. The [MIR extractor](../crates/svr-rustc/src/mir.rs)
and loan endpoints use the same pre-optimization body.

Both local and external calls carry rustc's `DefPathHash` in the raw report.
The [typed report](../crates/svr-ir/src/extraction.rs) pairs each
`functions` entry's `identity` with its `function`. Each `math` entry
also carries its own `identity`. The identifier is a 32-digit lowercase
hexadecimal string. The [wrapper](../crates/svr-rustc/src/wrapper.rs)
writes optional observations from a compiler probe to a separate file.
Those observations never enter the report or program.
`external_functions` supplies the resolved paths of referenced functions,
including `#[logic]` predicates used in program contracts.
When a callee is missing, the driver asks for it in a further pass over
the same Cargo selection, including any local helpers it calls.
A crate name identifies candidate Cargo units. A definition must match
the complete rustc identity in the final pass before its body can be
linked. The driver creates slots for the caller's public assumptions,
retaining the actual identities in the full program and the link receipts.
[Client proof data](programs/pure.md#reuse-a-client-proof) can save search.
Every verification still checks the current bodies and compiler bindings.
`inspect` reports only the original selection. `--module` follows proof
imports from the chosen module and skips lowering unrelated MIR.

A proof descriptor captures the module body. It preserves the
source text when it matches rustc's tokens, including line positions
used by the checker. Macro-generated bodies can use the expanded tokens
instead. Surrounding Rust items stay out of the proof parser. Only modules present in
that build are visible. Two modules with the same short name in different
scopes retain their distinct Rust identities.

For [mathematical imports](language.md#name-a-predicate), the driver
follows the resolved function identities in `definitions(...)`. The
[elaborator reconstructs the bodies](../crates/alaya-elab/src/language/resolution.rs)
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
