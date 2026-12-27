# Checking Rust with cargo alaya

Use [rustup](https://rustup.rs/) and [Elan](https://lean-lang.org/install/).
The [toolchain file](../rust-toolchain.toml) pins nightly-2026-12-17,
`rustc-dev` and LLVM for the entire Rust workspace. The driver and every
crate in the selected build must agree on rustc's metadata format.

```sh
cargo alaya
cargo alaya -p proofs
cargo alaya -p proofs --example definitions --no-search
cargo alaya -p laws
cargo alaya -p laws --module addition --no-search
cargo alaya -p contracts
cargo alaya -p limits
cargo alaya -p limit-client
cargo alaya inspect -p contracts --lib
cargo alaya extract
cargo alaya verify
```

The [Cargo alias](../.cargo/config.toml) runs the same binary from the
root and from `svr/`. No global subcommand installation is required.
The first run builds the driver, the Lean checker and any missing dependencies.

| Command | Scope |
| --- | --- |
| `cargo alaya` | Replay the core Alaya examples without search, check the default SVR proof modules, compare executable inputs and build the provider theorems. |
| `cargo alaya -p proofs` | Check pure proofs against independent statements, without search. |
| `cargo alaya -p laws` | Check the five default [program proof modules](../examples/laws/src), including typing and tree laws. |
| `cargo alaya -p laws --module addition --no-search` | Directly replay just the [smart addition proof](../examples/laws/src/smart_add.rs) under its restricted profile. |
| `cargo alaya -p contracts` | Compare typed models and both provider configurations, then build the model and provider proofs. |
| `cargo alaya -p limits` | Reconstruct the public predicate and library proofs, check the interface and verify the provider. |
| `cargo alaya -p limit-client` | Also check both clients against the public interface and link the result to execution. |
| `cargo alaya check -p NAME --lib` | Check the selected Cargo target. Use `--example NAME`, `--bin NAME` or `--test NAME` to choose another target. Ordinary proof targets need an active `#[alaya::module]`. |
| `cargo alaya inspect …` | Print the compiler report as JSON. This step performs no Lean replay. |
| `cargo alaya extract` | Check both visitors, typed models, trait targets and borrowing clients against the reviewed SVR inputs. Inspect the results in `svr/out/driver/`. |
| `cargo alaya verify GROUP` | Run one group in the [acceptance suite](../scripts/verify.sh). Omitting the group runs the four default groups in sequence. |

The workspace command and the five package shortcuts recompile the
selected Rust targets and elaborate the active modules on every run.
Lake tracks the resulting programs and their independent Lean statements.
For SVR the command also checks that the current programs equal the
[review inputs](programs/acceptance.md) that Lean reads. A source change
cannot silently refresh those files. Use an explicit Cargo target such
as `-p laws --lib` or `-p proofs --lib` to
replay directly, including when exploring a new proof. For an explicit
program target like `-p contracts --lib`, only the selected Rust inputs
are checked. Omit `--lib` to build the corresponding provider theorems.

Use `--module` for a quick check while editing. Cargo still compiles the
target. Only the selected proof module is replayed. Give a unique suffix
such as `addition`, a local path such as `crate::transport::lambda` or
the full path `laws::transport::lambda`. Enabling `--features comparison`
activates two modules called `lambda`. An ambiguous name lists the matching
paths. Run the package shortcut without `--module` to check all reviewed
statements and installed proofs.

`--no-search` asks Lean to check a fully explicit book. A book with
`auto()` calls that need evidence, such as [the tree proofs](../examples/laws/src/trees.rs),
can fail in this mode. The standard mode plans obligations in Lean, runs
Alaya's Rust solver and sends the evidence to the independent checker.
The [proof guide](language.md) covers exact replay of authored steps.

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

The target must build with the pinned compiler. Its own Cargo lockfile
is honored when present. The driver reads the source descriptor embedded
in the compiled module. Ordinary targets use the standard Alaya profile.
Use `inspect` with the same target to see its resolved model types,
ownership implementations and trait members. Checking a proof module in
a downstream crate does not certify adjacent Rust functions. A program
needs its own interpretation and execution proof. The [program adapters](programs/compiler.md)
are specific to the supported examples.

## Compiler boundary

The [subcommand](../crates/cargo-alaya/src/command.rs) uses Cargo's
[workspace wrapper](https://doc.rust-lang.org/cargo/reference/environment-variables.html)
with a fresh output for the selected target. The default check profile
avoids linking target executables. Dependencies stay cached.
The [driver](../crates/cargo-alaya/src/main.rs) runs inside rustc with the actual
edition, feature flags, module graph and external crates. It reads the
expanded proof and mathematical source descriptors from HIR in
[`after_analysis`](https://doc.rust-lang.org/nightly/nightly-rustc/rustc_driver_impl/trait.Callbacks.html).
The report separates proof modules (`books`), mathematical definitions
and goal descriptors (`math`), and model or trait implementations
(`declarations`). A proof descriptor captures the module body. It preserves the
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
