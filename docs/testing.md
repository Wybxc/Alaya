# Checking a language change

Use [`cargo alaya`](compiler.md) for an ordinary verification run. The
repository's [acceptance groups](../dev/ci/verify.sh) run independently
with the pinned toolchains, Bash and Python 3.11 or later.

| Command | Checks |
| --- | --- |
| `cargo xtask test-examples` | Every target under `examples/` and the [Rust guide snippets](../tests/integration/examples/guides.py) |
| `cargo xtask test proofs` | Kernel, release-mode inline VCs, proof modules including BI, source recovery and solver boundary |
| `cargo xtask test core` | SVR extraction, Rust and Lean integration, source-linked recursive models, borrowing and replay |
| `cargo xtask test links` | Independent search-tree library, archive integrity, offline Cargo snapshots, public contracts, stale and substituted providers |
| `cargo xtask test compiler` | Cargo selection and isolated mutations of typed models, call bindings and return operands |
| `cargo xtask regression` | Ordinary Rust bodies, stale artifacts, permission replay, modular calls and rejection cases |
| `cargo xtask test isolation` | [Dependency boundaries](../tests/regression/layers.py), tool-only cold build, a new downstream project and a client in another workspace |
| `cargo xtask test comparison` | Alternate SVR presentations and logical witness cases |
| `cargo xtask test extended` | Release binary comparison and additional Alaya language experiments |

The first seven run in parallel in CI. A bare `cargo xtask test` runs
the same seven locally in sequence. The last two are available on demand.

Use `cargo xtask test compiler` to check target selection without Lean.
The [downstream workspace](../tests/differential/compiler/verify.py) reuses one Cargo
cache across feature changes, an excluded dependency becoming a root,
a same-name library and binary, and `cfg(test)` builds. The program
checks also protect `--lib` from a broken sibling binary and check that
JSON reports a failed build for rejected contracts.
The [discovery tests](../tests/integration/examples/test_examples.py) create both
a virtual workspace and one whose root is a package. The examples group
checks that the runner finds each member and rejects an empty library,
a loop with no exit and a failed assertion even when the other library verifies.
It also tests the rejection of a Cargo alias pointing at the development
runner and direct Rust or Lean includes from outside the examples tree.
[Annotated loops](../tests/differential/programs/annotated_loops.rs) run
in both debug and release profiles. The controls reject an invalid invariant
even on a zero-trip loop, a nondecreasing measure and an invalid existential
witness. The [spatial replay test](../tests/differential/programs/Spatial.lean)
also reverses the arguments to an imported proof and checks rejection
before linking the original client to its provider.

The regression group checks that an error in a downstream crate highlights the exact
`auto` token, even after multibyte source text.
The [verification controls](../tests/regression/verification.py) start with a
plain library without Alaya dependencies. They check release-mode overflow,
unannotated methods and callees, moves and reinitialization at proof sites,
two-phase borrows, precise diagnostics and published artifacts. They reject
malformed graphs, loan facts and proof references. They also change the
Rust provider behind a stable interface, corrupt a cached proof and
attempt to link a different client body to a compiled theorem. The proofs group also
requires strict coverage of the release-mode inline example. The regression group checks
both borrowing providers.
The [BI tests](../tests/integration/language/spatial.py) import a proof
library into an unrelated Rust crate, check its laws against
[Lean statements](../tests/integration/language/SpatialBook.lean)
and use the Rust restoration proof after a physical store. They reject
missing rules, a changed dependency, stale values and repeated resources.
The [call tests](../tests/differential/programs/verify.py) check field
order, resolved function identity, marker placement, restoration and the
caller’s remaining postcondition in a fresh Cargo project.
The [permission tests](../tests/lean/LifetimeLogicTest/Permissions.lean) check exclusive
reborrows, release order, disjoint fields and sealed projections in Lean.

The [pure function checks](../tests/differential/programs/verify.py) run the installed-style
subcommand in a new package, mutate implementations and preconditions,
then replay and corrupt an exported program independently.
The cross-crate call test shares a callee through two paths. A weaker
guarantee must fail in the client and a changed implementation must fail
in the library. Selecting the library also checks an unrelated loop with
a false postcondition. [Further loops](../tests/differential/programs/loops.rs)
exercise both Cargo profiles, nested control flow, borrowed counters and
a user assertion at a header. Negative cases alter a back edge, invalidate
an invariant or stop decreasing on one branch. The [layout comparison](../tests/differential/programs/layout.py)
checks generated Rust products, native offsets, byte transport and malformed layouts.
A separate client increments a counter with a private field twice.
The checks reject missing overflow bounds, a substituted model and a
same-named runtime method in place of the ghost projection.
They also exercise a proof from a renamed dependency, reject a branch
that violates the lemma's premise and prevent reuse of a stale interface
after a provider failure under `--keep-going`. Errors in an imported
proof must highlight the provider's evidence in both a proof client and
a program client. A focused client rejects
a provider hidden by `cfg` while allowing a snapshot named by file path.
The ordering case splits a
trait, its implementation and its client across three crates. Substituting a
proof for the opposite order or weakening the implementation's conclusion
must fail, with the latter diagnostic pointing at the authored law.
Changing the selected predicate must also change the program obligation.
The same check applies to a renamed `#[logic]` predicate in another crate.
Removing a dependency from its artifact or substituting an ordinary
function with the same Rust type must fail.
[The kernel test](../tests/lean/SvrTest/Program.lean) replaces non-strict ordering
with strict ordering of the same type and requires rejection.

For individual language experiments, build the Lean hosts and Rust tools
once. The Python drivers use only the standard library. Run from the
checkout with the default Cargo target directory.

```sh
lake build alaya-proof
lake -d tests build test-batch
lake -d examples/laws build laws-proof
cargo build --locked -p alaya
lake -d tests env python3 -m tests.integration.language.controls
lake -d tests env python3 -m tests.integration.language.derivations
lake -d tests env python3 -m tests.integration.language.placement
cargo alaya --manifest-path examples/proofs/Cargo.toml
```

| Change | First check | What a passing check establishes |
| --- | --- | --- |
| Lowering, scopes, permissions, holes | `controls.py` | Counterexamples reach the expected phase. A valid last line cannot hide a bad step. A solver cannot silently replace assigned evidence. |
| Source writer or independent reader | `derivations.py` | Six standalone derivations generate Rust modules. Cargo accepts them. The reader recovers the fixed claim, ordered allowlist and original certificate without search. |
| Congruence inference | `placement.py` | Rust agrees with exhaustive Lean enumeration on success, ambiguity and failure. The script compares assigned operands and actual hole targets. |
| Proof expressions and induction | `lake -d tests env python3 -m tests.integration.language.books` | Rust examples elaborate afresh and Lake tracks each independently stated theorem and its inputs. All ordinary proofs in this group are closed. |
| Definitions and goals | `cargo test --locked -p alaya --test math --test language` | Descriptors, syntax trees and module signatures resolve to the same logical terms. Abstract members still require actual definitions. |
| Local mathematical imports | `cargo alaya --manifest-path examples/proofs/Cargo.toml --example definitions --no-search` | The compiler resolves the Rust paths and Lean checks both uses of the imported bodies without a solver. |
| Lightweight API | `cargo check --locked -p alaya --no-default-features` | The library can be used without the module front end. |

Pull requests and pushes to main also run `lake build`, `lake -d tests test`,
the Rust tests, formatting, Clippy and a request from
Lean answered by a Rust solver. To exercise implementation-specific
experiments, select **extended** when dispatching the workflow or run locally.

```sh
cargo xtask test extended
lake -d benchmarks exe proofBench 0 100
```

The extended suite compiles a [Rust program](../tests/differential/programs/dispatch.rs)
in release mode and verifies its annotated function without search.
Three Lean executables compare the exported IR with independent Rust results.

* [Dispatch](../tests/differential/programs/Dispatch.lean) runs all 393,216
  inputs (two `i8` values, a boolean and a three-way enum). It compares
  both mathematical outputs and the encoded bytes with the release binary.
* [Arithmetic](../tests/differential/programs/Arithmetic.lean) checks all
  393,216 pairs and operations for addition, subtraction and multiplication
  over `i8` and `u8`. The [Rust driver](../tests/differential/programs/arithmetic.rs)
  compares its release results against `overflowing_*`. Both profiles are
  verified under explicit preconditions. The interpreter also runs inputs
  outside those preconditions to test debug asserts and release wrapping.
* [Borrow](../tests/differential/programs/Borrow.lean) checks the selected field,
  visible writeback and nested results for 729 inputs per provider.

These comparisons exercise signed match values, branches, tuple fields,
overflow, owner updates and newtypes. General correctness of MIR extraction
remains open.

The language experiments check replacement, placement under binders, captured
induction hypotheses, mixed solver and authored work, and agreement of
explicit and inferred arguments. They share no theorem fixtures with the
default group. Run them when changing those mechanisms. Benchmarks and counts
of certificate nodes are measurements and have no pass threshold.

## Incremental Lean tests

Import each Lean test from the appropriate [test root](../tests/lean). Running
`lake -d tests test` follows the same imports as a focused build. This lets the
wire examples depend on the wire fixtures and the saved theorem depend
on the proof fixture independently. A directory glob on the parent library
would build both under the parent's dependencies and miss input changes.

The [shared axiom check](../Alaya/Language/Audit.lean) looks up installed
declarations and checks their transitive kernel dependencies. A missing
theorem or an axiom outside `propext`, `Quot.sound` and `Classical.choice`
fails the build. This also runs in the isolated provider and client
modules, independent of Lean's log format.

## Independent replay in one process

[KernelBatch](../tests/support/replay.py) sends the scope, permission and
derivation checks to the [test batch executable](../tests/lean/Support/Batch.lean) with
no solver on its executable path. The checker loads the standard Lean
imports once. Each request starts with that original environment and
fresh elaboration state. The batch finishes all requests and returns
a failing status if any request fails. The tests check every result,
including the reason for each rejection and a valid replay after failures.

## Retiring tests

Keep one fast witness for each independent correctness property and a
counterexample for each trust boundary. Move a slow comparison out of
routine acceptance if an independent theorem already checks the same law.
Remove diagnostics tied to retired syntax, documentation excerpt matches,
fixed job counts and duplicate replays. Keep permission, scope, dependency
and exact certificate checks even when the final propositions agree.

The [core proof targets](../tests/integration/language) consume fresh program inputs
from `target/alaya/books/`. Cargo supplies the active modules and Lake
tracks each input separately. A change to the inequality chain checks
`Steps` without recompiling induction. The extended experiments continue
to use temporary directories. The independent statements and dependency
audits remain in the corresponding Lean files.
