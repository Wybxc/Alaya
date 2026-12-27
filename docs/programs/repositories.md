# One repository, independent verification libraries

SVR is part of [Alaya](../../README.md). The import preserves both Git
histories. [Rust libraries and the driver](../../crates) serve the
[examples](../../examples). The [program verification package](../../svr)
contains Lean semantics, provider proofs and replay inputs. The [original SVR commit](https://github.com/Wybxc/self-verified-rust/commit/d3a04bb9994bc8e01f78386ef58d2481454b04a4)
is the second parent of the import. The Rust runtime and verification
library remain separate packages.

A change to binders, definitions or a public law often requires a Rust
consumer, a Lean interpretation and a counterexample to change together.
Through [776e70d](https://github.com/Wybxc/self-verified-rust/commit/776e70d6863b7274d3777865fb7ff628c5627caa),
102 first-parent SVR revisions had selected ten Alaya revisions. This
describes the initial development period. It makes the cost of keeping
two sets of dependency pins visible.

| Boundary | Current layout |
| --- | --- |
| Rust workspace | One [manifest](../../Cargo.toml), lockfile, toolchain and [Cargo command](../compiler.md). Runtime crates can build without the proof frontend. |
| Alaya | [Rust syntax and proof programs](../../crates/alaya-core/src) and [pure Lean checking](../../Alaya/Language) have no SVR or Noel dependency. |
| SVR | [Compiler hooks](../../crates/cargo-alaya/src/programs) and [execution and resource semantics](../../svr/Svr) use Alaya. The [SVR Lake project](../../svr/lakefile.toml) requires the parent directory. |
| CI | [Independent groups](acceptance.md) run proof replay, SVR semantics, compiler controls and staged links. |

The two Lake roots share a [Lean pin](../../lean-toolchain) and keep the extra resource dependencies out of pure
Lean builds. Run `lake test` from the root and `lake build Svr` from
`svr/`. They share the library's compiled outputs locally.

The [staging helper](../../svr/scripts/staging.py) supplies the root Cargo
manifest, local sources and inherited metadata for isolated builds.
The actual client replay still runs without the provider's proof,
certificate or source. Cross-repository revision checks have been
removed. Both resolvers use this checkout directly.
