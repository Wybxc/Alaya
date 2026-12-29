# Project-owned mathematical interpretations

This project pairs [Rust proof modules](src) with a
[Lean host](lean/Laws/Main.lean). Its [manifest](Cargo.toml) selects
the host and a profile for each module. The host passes the local libraries
to [`Svr.Verify.libraries`](../../Svr/Verify.lean). The shared kernel checks
the evidence under the selected mathematical interpretation.

Run from this directory.

```sh
cargo alaya --lib --deny-unverified
cargo alaya --module induction --no-search
cargo alaya --module addition --no-search
cargo alaya --lib -F comparison
```

| Rust module | Profile | Local definitions |
| --- | --- | --- |
| [induction](src/induction.rs) | `expressions` | [Expression induction](lean/Laws/Math/Profile.lean) |
| [addition](src/smart_add.rs) | `zero` | [Smart addition](lean/Laws/Runtime/Smart.lean) |
| [simplification](src/simplify_law.rs) | `simplify` | [Simplification equations](lean/Laws/Runtime/Law.lean) |
| [substitution](src/substitution_law.rs) | `substitution` | [Substitution equations](lean/Laws/Transform/Law.lean) |
| [trees](src/trees.rs) | `trees` | [Tree registry](lean/Laws/Tree/Registry.lean) |
| [transport::lambda](src/transport.rs) and [casts::lambda](src/typing.rs) | `stlc` | [Typing rules](lean/Laws/Stlc/Profile.lean) |

The comparison feature enables `casts::lambda`. Use a qualified module
path when both typing proofs are active. Verification of the recursive Rust
visitors is a [separate experiment](../../experiments/expression-transforms).
