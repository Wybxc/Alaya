# Checking Rust with cargo alaya

Use [rustup](https://rustup.rs/) and [Elan](https://lean-lang.org/install/).
The [toolchain file](../rust-toolchain.toml) pins nightly-2026-12-17,
`rustc-dev` and LLVM. The pin applies to this checkout. An application using
the pure [Rust library](../rust/alaya) can still build on stable Rust.

```sh
cargo alaya
cargo alaya -p alaya-examples
cargo alaya -p alaya-examples --example proofs --no-search
cargo alaya -p svr-examples --lib
cargo alaya inspect -p svr-spec --lib
cargo alaya extract
cargo alaya verify
```

The [Cargo alias](../.cargo/config.toml) runs the same binary from the
root and from `svr/`. No global subcommand installation is required.
The first run builds the driver, the Lean checker and any missing dependencies.

| Command | Scope |
| --- | --- |
| `cargo alaya` | Replay the core Alaya examples without search, check the default SVR proof modules, compare executable inputs and build the provider theorems. |
| `cargo alaya check -p NAME --lib` | Check the selected Cargo target. Use `--example NAME`, `--bin NAME` or `--test NAME` to choose another target. Ordinary proof targets need an active `#[alaya::module]`. |
| `cargo alaya inspect …` | Print the compiler report as JSON. This step performs no Lean replay. |
| `cargo alaya extract` | Check both visitors, typed models, trait targets and borrowing clients against the reviewed SVR inputs. Inspect the results in `svr/out/driver/`. |
| `cargo alaya verify GROUP` | Run one group in the [acceptance suite](../scripts/verify.sh). Omitting the group runs the four default groups in sequence. |

The workspace command and `cargo alaya -p alaya-examples` recompile the
selected Rust targets and elaborate the active modules on every run.
Lake tracks the resulting programs and their independent Lean statements.
For SVR the command also checks that the current programs equal the
[review inputs](../svr/docs/acceptance.md) that Lean reads. A source change
cannot silently refresh those files. Use an explicit Cargo target such
as `-p svr-examples --lib` or `-p alaya-examples --example proofs` to
replay directly, including when exploring a new proof.

`--no-search` asks Lean to check a fully explicit book. A book with
`auto()` calls that need evidence, such as [the tree proofs](../svr/crates/examples/src/trees.rs),
can fail in this mode. The standard mode plans obligations in Lean, runs
Alaya's Rust solver and sends the evidence to the independent checker.
The [proof guide](language.md) covers exact replay of authored steps.

## A separate Cargo target

For a Rust library with an Alaya dependency, put an inline proof module
in its own file. Cargo can select that file through `mod`, `include!` or
a feature. Run this from the Alaya checkout, replacing the manifest path.

```sh
cargo alaya --manifest-path ../example/Cargo.toml --lib --no-search
```

The target must build with the pinned compiler. Its own Cargo lockfile
is honored when present. The driver reads the source descriptor embedded
in the compiled module. Ordinary targets use the standard Alaya profile.
SVR profiles and linked cross-crate contracts are project-specific.

## Compiler boundary

The [subcommand](../compiler/src/command.rs) uses Cargo's
[workspace wrapper](https://doc.rust-lang.org/cargo/reference/environment-variables.html)
with a fresh output for the selected target. Dependencies stay cached.
The [driver](../compiler/src/main.rs) runs inside rustc with the actual
edition, feature flags, module graph and external crates. It reads the
expanded `alaya::language::Source` constant from HIR in
[`after_analysis`](https://doc.rust-lang.org/nightly/nightly-rustc/rustc_driver_impl/trait.Callbacks.html).
The descriptor contains the original source. Only modules present in
that build are visible. Two modules with the same short name in different
scopes retain their distinct Rust identities.

Rust parses the host language. [Procedural macros](https://doc.rust-lang.org/reference/procedural-macros.html)
preserve ghost declarations that have no executable body. Alaya elaborates
the mathematical terms against a verifier-selected catalog. This last
step still uses Rust syntax trees from `syn`, including for extracted
modules. A compiler callback cannot make arbitrary new tokens outside
an attribute or macro legal Rust.

The [SVR hooks](../svr/docs/compiler.md) read concrete Rust types,
trait instances and MIR. Rust contributes candidate declarations and
link information. The [Lean checker](../Alaya/Language) fixes the
logical meaning, rules and permissions. Theorems about SVR's source
semantics do not constitute a compiler correctness proof.
