# Repository layout

SVR is the root [Lake package](../../lakefile.toml). Its three libraries
share one Lean toolchain and lockfile. The [Cargo workspace](../../Cargo.toml)
contains the runtime crates, proofs, macros and compiler driver.

| Import | Responsibility |
| --- | --- |
| [`Alaya`](../../Alaya.lean) | Mathematical terms, checked rules and proof evidence. [`Alaya.Language`](../../Alaya/Language) handles proof modules. |
| [`LifetimeLogic`](../../LifetimeLogic.lean) | Generic permissions, loan names and observations. [`LifetimeLogic.Noel`](../../LifetimeLogic/Noel.lean) adds a spatial interpretation. |
| [`Svr`](../../Svr.lean) | Rust graphs, specifications, program semantics, verification and linking. |
| [`Svr.Validation`](../../Svr/Validation.lean) | Concrete runtime and borrow models, example providers and reviewed inputs. |

Run commands at the repository root.

```sh
lake build Alaya Alaya.Language
lake build LifetimeLogic
lake build Svr
lake test
cargo alaya verify
```

[AlayaTest](../../AlayaTest.lean) exercises the independent proof language.
[SvrTest](../../SvrTest.lean) includes those tests plus program and loan
checks. The [validation directory](../../validation) holds additional
[acceptance groups](acceptance.md). The [staging helper](../../validation/scripts/staging.py)
assembles isolated Cargo workspaces for client replay. The client can
be checked without access to the provider's private implementation.

The [search-tree example](../../examples/search-tree/lakefile.toml)
is a separate downstream Lake project depending on `svr`. It defines its
own interpretation of the proof language.
