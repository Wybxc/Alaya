# Testing the public verifier

Run `cargo xtask test` at the repository root. Each CI group also runs alone
on a fresh checkout. The [acceptance guide](../docs/programs/acceptance.md)
lists the groups and their prerequisites.

| Directory | What it checks |
| --- | --- |
| [lean](lean) | Independent Lean test roots for [Alaya](lean/AlayaTest.lean), [lifetime logic](lean/LifetimeLogicTest.lean) and [SVR](lean/SvrTest.lean) |
| [fixtures](fixtures) | Fixed wire data and a mathematical certificate shared by the kernel and Rust tests |
| [integration/examples](integration/examples) | Cargo target discovery, coverage and documentation examples |
| [integration/language](integration/language) | Source elaboration, proof placement, independently stated theorems and negative cases |
| [integration/borrowing](integration/borrowing) | A single compiled client theorem linked to both borrow providers |
| [integration/limits](integration/limits) | Public exports, search caching, private changes, stronger contracts and stale evidence |
| [integration/laws](integration/laws) | Author-to-artifact comparison and alternative mathematical derivations |
| [differential/compiler](differential/compiler) | Typed HIR, MIR and an independent Rust serializer compared with reviewed inputs |
| [differential/programs](differential/programs) | Downstream calls, proof imports, and finite-domain Rust versus Lean execution |
| [regression](regression) | Dependency boundaries, a tool-only build, unsupported bodies, stale receipts, permission mutations and diagnostics |
| [support](support) | Shared process and temporary workspace helpers |

## Run a focused check

```sh
lake -d tests test
cargo test --manifest-path tests/Cargo.toml --locked -p integration-tests
cargo xtask test-examples
cargo xtask extract
cargo xtask regression
cargo xtask test isolation
cargo xtask test links
```

The [test Lake package](lakefile.toml) tracks the external inputs of
individual modules. `cargo xtask test core` generates current Rust artifacts
before compiling the corresponding Lean roots. Use [the public examples](../examples)
to learn the user-facing commands.

## Which checker runs?

`cargo alaya` selects the [standard checker](../Checker/Main.lean) unless the
project explicitly declares a different interpretation. [Laws](../examples/laws)
and [search-tree](../examples/search-tree) own their checker entry points.
Both use the generic [verification host](../Svr/Verify.lean).

The [batch runner](lean/Support/Batch.lean) shares a kernel initialization
across independent negative cases. The [link runner](integration/limits/lean/LimitTest/Links.lean)
checks the staged public interface and private implementation separately.
The [compiler probe](differential/compiler/driver) observes selected definitions
inside rustc and compares them with test data. These three tools are built by
the tests. A user project does not load them.

## Add a test

Keep crate-local unit tests under the crate's `tests/` directory. For a public
behavior change, exercise the installed command or the repository's public alias.
Pair a successful input with a type-correct change that should fail. For a
verification-rule change, also vary names, nesting, types or control flow.
[Isolation](regression/isolation.py) checks a fresh project and a renamed
dependency from a second workspace, including a warm Cargo build and a broken
provider. [Dependency checks](regression/layers.py) run before the isolated build.
